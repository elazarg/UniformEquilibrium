# Independent review of the tie-free three-winner criterion

I checked the section “Exactly when the three-winner fiber contains any
tie-free law” and the preceding five-block argument in the
[W11 notebook](../notes/ASTRA_CAP_SECTION__THE_COST_OF_RETURNING_THREE_W11_CHILDREN_TO_ZERO.md).
The equivalence holds for an unspecified winning payoff in the indicated
three-player child. This review concerns ordinary mathematics.

In the pooled clock construction, the distance between the outermost
occupied midpoints in a finite set contains half of both endpoint
masses and all intervening pooled mass. The mass of an interval of
diameter d containing at least two occupied midpoints is at most 2d,
by exhaustion if necessary. If a limiting atom has mass a, choose a
continuity neighborhood of diameter less than a/4. Eventually it contains
one occupied physical date, and that date tends to the atom. Thus a common
limiting atom preserves the actual equality of independent draws, including
an independent redraw of one player's clock. Independent draws have zero
probability of coinciding at a common nonatomic location. Strict order
follows directly from almost-sure convergence under independent quantile
couplings.

In the redraw argument, any three distinct ordered neighborhoods with
the prohibited owner pattern and positive reached mass give a positive
probability of a strict-between event. One can keep the remaining rival
past the middle neighborhood because the last neighborhood is reached.
Restricting to continuity intervals on either side of owner 2 removes
its first incidences there. After the resulting finite block bound,
a continuity cut inside the last nonempty monochromatic block has positive
limiting reach. If the block consists of a single atom, the midpoint
argument gives a cut just before it. At the selected cut, the conditional
first-exit law tends to the indicated vertex because independent draws
absorb surely on the compact ordered interval and their order, including
physical ties, converges. Returning to physical calendars conditions each
clock on surviving the same deterministic cut. The conditioned clocks
remain independent and almost surely finite. Pasting any full conditional
deviation after honest prefix play bounds its gain by the original regret
divided by the probability of reaching the cut. This establishes an actual
three-winner source at the vertex, including its full unilateral tests.

At a vertex each other player's first hazard vanishes. Its immediate
deadline against the remaining owner's limiting first hazard therefore
gives the stated pair-joining inequality. For sufficiency, each vertex
owner has a hostile rival. The proposed two geometric clocks are
individually finite, and the chance that the slower rival acts no later
than the hostile clock, or that a specified deadline matches the hostile
clock, vanishes uniformly over deadlines. The required punishment
therefore works in the original signed child after restoring row shifts.
The earlier vertex test then applies. The resulting vertex may have
a different winning payoff from the initial source.

## Original four-player statement

I also checked the section “Full-game consequence when one identity is
asymptotically omitted.” In the stated W11 labels, omissions 0, 1, 2,
3 leave respectively owners 3, 2, 0, 1 with two equal rival signs.
Restrict the redraws to pairs of sampled finite times. All changed
payoffs then absorb and row centering cancels on the changed samples,
even if other trials have Never draws. Pooling the finite parts of all
four clocks preserves the midpoint bound. The separate isolated Never
point preserves its atom, and joint Never has limiting probability zero.
Vanishing first-exit incidence of the omitted player excludes its clock
from every reached part of a pattern used by the redraw proof. It does
not require deleting that player's clock.

At a cut with limiting joint reach s>0, each player can follow the
original strategy to the cut and switch to its conditional best
response if play is still live. Up to the cut the distribution is
unchanged. This gives the unrestricted conditional regret bound d/s
also for the omitted player, irrespective of its own Never probability
and of its behavior after the cut. Its immediate response on the
restarted original calendar is finite, while its assigned payoff tends
to the named singleton receipt. This verifies the fourth guard on the
same hazard subsequence. The converse can punish refusal by a diffuse
hostile rival after a finite solo block. Every unilateral replacement
then encounters absorption with a geometric tail bound, sufficient
for both the stated terminal profiles and the fixed signed uniform
target. The claim on all four incidence floors follows by taking
subsequences over the finite set of identities. No full-class existence
claim follows from failure of the four singleton tests.
