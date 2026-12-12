# Independent audit of payoff-changing completion by deleting one private clock

The [source theorem](../notes/GLOBAL_INDEPENDENT__PAYOFF_CHANGING_COMPLETION_BY_DELETING_ONE_PRIVATE_CLOCK.md) passes. In the native table the private law of the chosen owner becomes λ times its old law plus (1−λ) times Never. Although the latter coefficient is negative, the new law is positive exactly for λ≤1/f. For the chosen owner the response cap stays fixed, and its new debt is λ times old debt minus (λ−1) times its cap surplus over Never. For every other owner the signed response gain at every deadline is affine in the modified law, including the Never response. Taking suprema gives exactly the displayed bound. The minimum response gain after deletion, rather than the maximum, controls this estimate. No truncation to finite support is needed.

For two material owners censoring every other clock to Never has error at most twice the payoff bound times the sum of the censored finite masses, uniformly for each prescription and each pure deviation. For the quiet owner's margin at a finite deadline against the remaining rival, the earlier-rival contributions cancel, the simultaneous contribution is minus its join increment, and the strictly later finite contribution is its foreign singleton receipt. At Never the margin is zero. The remaining active owner has zero at every response. Choosing λ=1/f for the censored source gives exact joint absorption provided f>0, and λ bounded along the sequence suffices for vanishing debt. Vanishing f alone cannot be used without a rate on the two errors. The fixed signed endpoint requires a convergent subsequence of the changed payoff and the cited weak-blocker completion of all four private clocks. This gives the existence of a target which can differ from the original target.

The earlier solo first-exit reweighting acts on first-exit masses. This dilation acts on a single private law, including positive masses at dates shared with other owners. The prior two-first-quitter stationarity test imposes its own stationary conclusions and hypotheses. The new proof does not recover the old root's conditional-on-exit payoff in general.

## Placement in the 21 strict singleton classes

In the printed labels of FIN4_SINGLETON_SIGN_CLASSES.py, the list below gives every ordered pair ab for which making a surely finite leaves b with negative singleton receipts for both quiet owners. At each such pair **both actual joining increments toward b must also be nonnegative**. These are checks in the actual joining table. Neither singleton signs nor this enumeration imply those checks. For sources with both moving-owner target coordinates strictly positive and interior Never, the Never offers force both mutual singleton receipts to be positive. The last column applies that further filter. A dash denotes the empty set.

| W | ab | ab at positive active targets |
|---|---|---|
|1|10 20 21 30 32|–|
|2|02 10 12 20 30 32|–|
|3|10 20 30 32|–|
|4|02 12 21 30 32|30|
|5|21 30 32|30|
|6|20 21 32|–|
|7|02 12 20 32|–|
|8|20 32|–|
|9|03 12 21 30|03 12 21 30|
|10|03 21 30|03 21 30|
|11|10 12 20 30|12|
|12|10 20 30|–|
|13|12 30|12 30|
|14|03 12|03 12|
|15|01 20 21 31|–|
|16|20 31|31|
|17|01 21 31|–|
|18|20 21|21|
|19|20|–|
|20|12 21|12 21|
|21|21|21|

Reproduce from the repository root.

```sh
PYTHONPATH=math/experiments python3 - <<'PY'
from itertools import permutations
from FIN4_SINGLETON_SIGN_CLASSES import EDGES, I, WITNESSES
for k, X in enumerate(WITNESSES, 1):
    G = dict(zip(EDGES, X))
    pairs = [(a,b) for a,b in permutations(I, 2)
             if all(G[e,b] < 0 for e in I if e not in (a,b))]
    positive = [(a,b) for a,b in pairs if G[a,b] > 0 and G[b,a] > 0]
    print(k, pairs, positive)
PY
```

On the W9 application, the independent event that every other owner draws Never has probability at least the joint Never mass. This converts vanishing incidence to vanishing private mass. At interior Never each owner's cap shortfall over its Never offer tends to zero because its Never atom is bounded below. In the three-rival deleted law the probability of any outcome involving the mate is at most the mate finite mass, and the probability of precisely 23 is bounded by the actual pair-23 exit probability divided by the removed owner's Never probability. These facts give the two displayed target bounds separately and simultaneously. A lower bound on exactly-23 exit mass implies a macroscopic collision date by anti-diffusion. In fact a macroscopic exactly-23 date follows by applying the same argument to its own thinned masses: away from dates with large joint hazard, total collision mass is small, and at reaches bounded below the number of dates with large hazard is bounded.

For the first pair calculation, the odds form of each forced-quit comparison contains only a linear rival term for either mover and a bilinear pair-join term for the quiet owners. Replacing child and both odds by λ times their old values leaves the stated surplus; each weak outsider with a nonpositive pair join stays content, and every strict row stays so for λ sufficiently near one. Both conditional suffix Never and first-date blank probabilities decrease. The original root payoff need not be restored. This argument uses the stated retimability of the lower suffix along positive offsets.

For a componentwise strictly positive target at an interior-Never source the positive mutual pairs exhaust the candidates, since each active owner's Never receipt is its mate's finite mass times the mate's singleton award. Consequently W1,W6,W15 have no such two-owner source even before any higher inputs. At W4,W5,W9,W10,W11,W13,W14,W16,W18 each possible mutual pair has an eligible unchanged donor. If at least one such orientation per pair meets both quiet joining signs, the deletion argument produces an absorbing payoff from any such source. Under the contrary absorbing-gap hypothesis all these sources must have at least three material owners. W20 and W21 additionally have mutual pair 03 with neither orientation eligible. W2,W3,W7,W8,W12,W17,W19 have mutual pairs but no eligible orientation on any of them. To reproduce these tiers enumerate unordered pairs with both G[a,b] and G[b,a] positive and compare to the last column after forgetting orientations.

## Independent audit of the slower geometric clock

The additional fixed-k proof passes, including escaping mark dates. After censoring the two negligible clocks, each active Never atom is bounded below, so its averaged regret bounds cap minus Never by a vanishing number. Before a threshold crossing by δ total mass, the current rival atom and all finite mass removed since the cut are separately bounded by δ. The chosen inequality makes the deadline-minus-Never deficit uniformly negative. Thus the total pre-crossing mass tends to zero. One crossing atom is bounded below, forcing the precisely positive atom in the opposite row and then the reciprocal equality. Strict own join excludes consumption fraction one. The induction at each fixed k preserves two positive residuals and does not assert a bound on k uniform over the approximants.

At an outsider's marked deadline, earlier private draws give zero difference between prescribed Never and that deadline. The two single-owner remainder terms occur when the other rival's draw is literal Never; when both remaining draws are finite their total contribution is bounded by twice the payoff bound times the product of the remaining unconditional masses. This covers all draws. The different-rate limit yields the two outsider inequalities simultaneously. A lone geometric owner is indifferent among all native responses, and its mate satisfies the corresponding stationary inequality with equality. In the original game the weak-blocker signed single-clock completion is still required. A perturbation preserving a positive absorbing gap need not preserve the given two-clock source or an interior least Never.

The previously accepted [uniform three-owner dispersion theorem](../exports/UNIFORM_THREE_OWNER_TAIL_DISPERSION.md), sections 5–6, already excludes this generic source and constructs exactly this larger-rate solo with all outsider guards. Its section 8 also handles moving cuts when total finite mass vanishes. The new cross-product is the old cross-product since d=J−G. The fixed-k proof is shorter for the positive-target branch. It does not add generic source exclusions or justify a second export for the geometric endpoint. The older hexagon W9 analysis also excludes two owners for certain strict joining signs without appealing to the unequal-rate test.

## The negative-singleton named-player bound

The estimate D+f_m≥cβ for an invaded volunteer whose two outsider singletons are hostile passes. In each pure deadline comparison every earlier rival exit cancels. The two single-finite terms have uniformly negative sign with absolute coefficient at least min(−G_ve,d_v(e)) times the other rival's private Never mass, while the both-finite residual is at most 2M times the product of both remaining masses. This yields s≤C D when s is below the fixed threshold. After censoring m, the last crossing from above b to below b leaves both outsider residuals O(D) on a conditional suffix of reach bounded below. The single-owner coupling eliminates the remaining volunteer's residual on that suffix. The current limiting row must then be Nash against zero, since either pure first response followed by the same child yields a legal deviation at bounded-below reach. Its active outsider gets a strictly negative joining gain if another rival is active, and a lone outsider is invaded by the volunteer. Thus the contradiction at the threshold is physical and works at arbitrary fixed signed higher passive receipts.

For both orientations on W9 the role-labeled favorite pairs must be 01 and 23 with volunteer pair 01, so both volunteers dislike each outsider. With these roles and physical joining word 197577, D+min(f_0,f_1)≥cβ on every actual native calendar under positive absorbing gap. In the printed W9 singleton representative the favorite pairs are 03 and 12. A simultaneous permutation (0,3,1,2) transports the word to 1639724 and the named volunteer pair to 03. The unpermuted word together with unpermuted printed W9 does not satisfy this two-volunteer criterion. The older sorted dispersion guarantees a third owner but does not specify these identities. The positive-singleton named-owner export has the opposite unary inequalities and additionally constrains the passive pair price.

With fixed physical roles the sufficient signs fix precisely fourteen slots: each volunteer joins each outsider singleton positively, and each outsider has negative increments against the two volunteers separately, its own mate, and its mate together with either volunteer. In the cube(4) order the four positive slots are 8,9,16,17; the negatives are 1,2,4,5,10,12,14,18,20,22. Using the baseline enumeration in the W3 lookup of the [reach-moments note](../notes/FIN4_GLOBAL_MIDDLE__EXACT_REACH_MOMENTS_AT_POSITIVE_NEVER_MASS.md), replace fixed by these bits. residual_count returns 1424 out of 16384. These are counts for a conditional native-source restriction.

## Four named shares at W9

The twelve-bit W9 proof passes. Each missing player's mate has negative G and positive joining increments against either of the other players individually, giving the small-tail linear bound. Its last-crossing test requires only products with no sure hazard since the original Never collar bounds every conditional hazard above by 1−η. On a triple the missing owner's mate strictly prefers Quit regardless of either rival probability provided there is some rival activity. On a nonmate pair either participant has strict positive singleton joining gain. On a mate pair a nonmate outsider strictly wants to join, even if both participant increments are zero. A sole participant is invaded by either nonmate. Hence all four named linear estimates hold simultaneously at every original cut with the one constant given by their minimum. The sixteen remaining joins and all passive higher receipts may vary independently. The census slots are precisely the three edges joining each recipient to a subset of both nonmates, and the four-census counter gives 3,072 residual words. These are native-source restrictions on actual strict hard singleton data; a positive absorbing gap itself is not known on a raw instance.

The earlier four-finite-clocks export restricts selected original minima and obtains surely finite constructed clocks. The earlier isolated W9 exact-tail theorem needs a particular payoff calibration. Neither gives the new linear floor on all native calendars at every original cut for these raw open sign classes. For a complementary printed W11 column the same proper-only observation combines with a favorable-singleton constraint; the result is in the final W11 subsection of the reach-moments note.

On physical 197577 with printed 1639724, if exactly one outsider is missing at a positive-END source, censor its negligible private finite mass. The other outsider's two singleton receipts against the volunteers are negative, so its positive Never return forces positive passive 01 price and positive total probability that its two volunteer rivals first exit jointly. The active outsider's literal Never probability bounded below transfers this to the actual probability of exactly 01 first exit. For its date probabilities w_t the bound ∑√w_t≤∑√(p_0(t)p_1(t))≤1 gives sup w_t≥(∑w_t)². Hence a material 01 date is needed directly in the physically correct labels.
