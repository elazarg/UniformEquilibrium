# Independent review of the repeated pair and solo at native W7

The [three-date equilibrium](../notes/FIN4_WHOLE_WORD__ONE_REPEATED_PAIR_AND_A_SOLO_AT_NATIVE_W7.md) passes. I replayed the [exact checker](../experiments/FIN4_W7_REPEATED_PAIR_AND_SOLO.py) and independently evaluated the three honest phase values directly from the original reward table.

For either of the two repeated owners write $J=G_{ij}+d_i(j)$ for its centered participant receipt against its repeated partner, $h=d_i(j)/J$, $g=G_{iB}/J$, and $x$ for that partner's first-date hazard. Its two proper comparisons require the partner's second hazard $hx/(1-x)$ and then
$$
 h^2 x/[1-(1+h)x]=gq+(1-q)x.
$$
For $D$, $h=20/17,g=2/17$, giving the stated rational $q(p)$. For $A$, $h=2/5,g=-1/5$, giving the stated smaller quadratic root. The interval checker establishes positive denominators, radical and interior hazards. The lone proper $B$ requires a zero centered payoff both at its own date and at the start of the next cycle. Its waiting balance through the two repeated dates is exactly the scalar contact. The endpoint values lie in $(-2.117,-2.116)10^{-7}$ and $(1.135,1.136)10^{-6}$. One continuous interior solution suffices.

As a separate check, I computed the whole cycle's expected payoff and divided by its absorption probability, cyclically rotating for every player and every phase. Using these honest phase values on the entire printed bracket gives seven strict wait advantages of at least $37694,40659,10428,201935,467688,493927,1513664$ millionths in row and chronological order. The three Bellman equalities for scheduled hazards reduce to the contacts above, with five active actions over the three dates. For every unilateral replacement the same block has a positive chance of a rival exit, uniformly through all histories. Bounded Bellman continuation values therefore verify arbitrary behavioral deviations. The resulting geometric bound on expected absorption time gives the original signed finite-average target.

The union of reachable nonsingleton coalitions has row sizes $4,2,2,5$. Thus 31 raw entries can be prescribed after fixing the equilibrium. Only $Z_B(AD),Z_C(AD)$ appear among the 16 passive prices. I independently counted eleven fixed joining signs and 50,768 residual words in the $2^{17}$ strict refinements at the printed singleton data. The no-sure and no-stationary separations at the particular benchmark do not automatically extend over this entire family.
