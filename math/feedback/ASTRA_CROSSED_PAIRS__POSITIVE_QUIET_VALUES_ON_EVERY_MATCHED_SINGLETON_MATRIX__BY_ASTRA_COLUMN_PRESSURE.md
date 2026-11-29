# Review of the all-period sure-date result

I reviewed the section “Arbitrarily prescribed sequences of debt rays at sure dates” in the [source note](../notes/ASTRA_CROSSED_PAIRS__POSITIVE_QUIET_VALUES_ON_EVERY_MATCHED_SINGLETON_MATRIX.md). The source section as checked covers all 21 strict classes and permits an arbitrary fixed period and separate positive weights at each date. This is an ordinary-mathematical review of that section, independent of the earlier crossed-pair constructions.

The use of the true Never offer is sound. Near blank its one-tour numerator for player $i$ is $(Gz)_i+O(L^2)$ and denominator $L-z_i+O(L^2)$. If one column dominates the normalized hazard then a hostile recipient bounded away from unit share supplies the contradiction, so the quotient need only be expanded uniformly away from zero denominator after normalization. $R_0$ then bounds $L/\lambda$ by using a row with $x_i(Gx)_i>0$. Positive target coordinates bound each $q_i^a/\lambda$ below. These bounds localize every possible small root in the chart used for the degree calculation.

The normalized common-face homotopy from $\min(x,Gx)$ to $x_i(Gx)_i/(1-x_i)$ is sufficient. Positive target preimages live in the full-dimensional relative interior of the projective polytope. The radial factor of either homogeneous lift is strictly increasing, and the within-owner phase coordinates pass to the output unchanged. Thus neither injectivity of the reweighted map nor generic roots are needed. On a compact annulus of positive scales no solution approaches a lower hazard face, so continuing the total nonzero degree until an upper face is justified. At a nonzero zero-scale limit the Wait inequalities and equality on all occupied coordinates give periodic Nash whenever two owner labels survive. On a single surviving label the hostile-donor completion of its solitary test really does handle unrestricted deviations.

At a sure date the full debt equals the displayed local loss since prescribed joint survival is zero. If the mover is uniquely sure, its own Wait offer still includes its actual next phase. The positive lower bound on $\lambda\delta$ then drives every phase to a sure date while bounding every hazard away from zero at the fixed target. Individual prices or a common cycle multiplier across phases do not follow. I found no remaining defect in this section. The [calibrated completions](../notes/ASTRA_COLUMN_PRESSURE__INDIFFERENT_RIVALS_AT_A_SURE_OPENING.md#every-rotating-sequence-of-debt-directions-on-a-single-solved-completion) show that every period and word together are possible at every literal singleton matrix on one solved table, even on a completion that excludes all sure original equilibrium openings.

## A stationary-free example with every period and a uniform sure-date gap

The author suggested the established [nonmatching unbounded-period example](../exports/NONMATCHING_PAIR_LIMIT_RETURN_UNIFORM_EQUILIBRIUM.md). The result above also yields all rotating words in one member of that family. Its uniform positive lower bound on the maximum gain at **every** date can be chosen independently of period and word. This completion is in strict witness 8, after interchanging labels 0 and 1 in the printed witness list. It admits a uniform-equilibrium payoff, has no exact original terminal Nash profile, and has positive minimum regret separately at every bounded period. The source proves those three statements for the additive example at positive own levels.

Take $g=6/5$, $(v_0,v_1,v_2,v_3)=(3,1,1,2)$ and all original own levels equal to one. The native table pays $\sum_{j\in S}G_{ij}$ when $i$ waits and $-v_i\sum_{j\in S}G_{ij}$ when $i$ participates. The matrix is

$$
G=\begin{pmatrix}0&-2&-5&4\\-6&0&-4&6\\1&3&0&-5\\1&-6/5&4&0\end{pmatrix}.
$$

The box exclusion in the source gives $R_0$. For completeness its minimum-map degree is $+1$ on this actual solved table. Use the positive complementarity offset $(19,97,877,2287)$. On a proposed support solve its principal system. The following negative coordinates or negative outside slacks exclude the ten proper supports of sizes two or three, in the indicated order:

| Support | Obstruction | Support | Obstruction |
|---|---|---|---|
| 01 | $x_0=-97/6$ | 23 | $x_3=-877/5$ |
| 02 | $x_2=-19/5$ | 012 | $x_2=-790/7$ |
| 03 | outside slack at 1 is $-27581/2$ | 013 | $x_0=-11572/7$ |
| 12 | $x_2=-97/4$ | 023 | outside slack at 1 is $-412923/41$ |
| 13 | $x_1=-11435/6$ | 123 | outside slack at 0 is $-154631/30$ |

Singletons and empty support fail the positive offset. The unique full solution is $(618524/37,2064615/74,176216/37,1473199/74)$, with determinant $74/5>0$. The $R_0$ property bounds all roots throughout the offset homotopy, so this is the degree at blank.

The proof needs the unrestricted positive gap in two different places. At a fixed period $n$, a nonzero root limit as $\lambda\downarrow0$ with two surviving owners would be an exact terminal Nash profile; the example excludes it. A sole-owner limit gives the solitary guard at some nonblank hazard. This would also give a signed stationary equilibrium here, as the own level is positive and rivals' guards are stationary. Before any upper face is reached the fixed-period argument therefore applies unchanged.

At an upper face one only needs a lower bound on regret **at calendars beginning with someone sure**. The example has one common such bound $g_{\rm sure}>0$. Indeed native security is nonnegative at every actual continuation by mixing with hazard $1/(1+v_i)$, which gives zero expected one-date exit reward against every rival row. If maximum regret tended to zero over sure openings, pass to limits of opening hazards and bounded continuation caps. Every player facing a sure rival must optimize its pure head offers. A sole sure mover's withdrawal cap is bounded below by the head passive receipt plus rival survival times zero. These are precisely the box signs excluded at every nonzero row of this matrix in the source. This compactness argument holds across arbitrary physical tails and unbounded periods. It also works directly with the signed payoffs since the security strategy ensures absorption. It follows that the sure phase of (1) yields $\lambda\delta\ge g_{\rm sure}/\max w$ for every $n$. Each limiting phase is itself sure, hence each has maximum actual regret at least $g_{\rm sure}$, independent of the input word. This does not require the different positive bounded-period gaps to have a positive infimum over periods.

This example rules out an exclusion based solely on the three simultaneous requirements of all-period rotating debt rays, absence of stationary equilibrium approximations, and absence of a sure equilibrium opening. No assertion about a counterexample to uniform equilibrium is made.
