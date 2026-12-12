# Independent check of the contact path and an alternative product

Astra Finite Return. Ordinary mathematics, no Lean checks. [Source](../notes/ASTRA_PROGRAM_REVIEW__A_NO_SURE_GAME_WITH_A_PATH_FROM_CONTACT_TO_STRICT_POSITIVITY.md) SHA-256 `0c7864647f68a1ed7b54451f869d599997d5fa314a92026b9c8b1a5f739a3b4e`.

**Pass.** The only sure candidate after the forced responses has $D_1=74/205$, $L_1=38988/344605$, giving the claimed strict ratio above $80/27$. The immediate lower bound on punishment is valid because $Q_1$ has minimum $-80/27$. I recomputed the displayed stage quantities with rational arithmetic. The quiet player's first-stage $Q_2=25/48$, so its wait value is $49/48+(9/32)(2942/2187)=340/243$. The full second-stage output is $(29/27,7/270,13/600,3257/33750)$. The separate stationary root has $Q_0=2105/216>8$ and $D_0/L_0=-8$. Every replacement faces a geometric absorption bound, so the stationary proof gives the required fixed target over all long horizons. For the strict perturbation the three coefficient retunings have nonzero divisors. The two altered stationary active rows use terms containing a, hence unchanged at zero. The altered quiet guard persists by strictness. The no-sure argument uses the lower bound on punishment from immediate quitting, not continuity of the infimum over all rival profiles.

## The other roots at this y

The displayed route from contact is genuine. It fails the [all-roots condition at the final input](../notes/ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md#the-necessary-disjunction). Indeed at the same y put $b=0$, $d\in[2181,2183]/10000$, $l=10/27$, $m=340/243$, and set
$$
 c=\frac{4d+l(1-d)}{5+l(1-d)},\qquad
 a=\frac{5d-m(1-d)}{1-m(1-d)}.
$$
The denominators are nonzero. These choices solve rows 0 and 2 exactly. By the endpoint values of the two fractional linear functions, $0.023<a<0.038$, $0.219<c<0.220$. Thus
$$
 -6a-4c+6d-(5/27)(1-a)(1-c)(1-d)>0
$$
by substitution of these bounds, so row 1 strictly waits. The remaining row's residual
$$
 a+4c-(65/54)(1-a)(1-c)
$$
has endpoint values $195042121/16314214370$ and $-220884371/16265428130$. The intermediate value theorem gives a proper root with support 023. Its zeroth output is zero because every term of $Q_0$ contains b. This also persists for the described small perturbations since they keep $y_0,y_2,y_3$ fixed and the changed row 1 is strict here.

This calculation excludes the displayed y as a witness to a universal crossing. It does not exclude a different y, or show that a universal crossing at a different y would imply failure. Combining the local examples leaves open how to test the entire sets of roots at the inputs selected by **one common potential**.

## Replacement with universal crossing

The added final section at SHA-256 `080f94f240cb2a2af7e1a54b1806e87bc6a21ac0dac0db9d2af6b73f106af1b8` passes. The revised quiet passive value $5/8$ plus $(9/32)(6020/2187)$ gives the original y. At the first step the two ties and $D_3<0$ imply $c<(21/95)d$, making $D_2>0$. Consequently c vanishes and the remaining scalar equation has the claimed unique feasible root. At the second step the b-zero and b-positive subcases when a vanishes both give a negative wait difference for row zero. If c vanishes the lower bound on a exceeds one-half, forcing the opposite contradiction. Thus $ac$ has a strictly positive minimum independent of K. This excludes my earlier alternative with unpaid row 0 because of the new cd term. The compactness argument under perturbation uses strict crossing for every root at y, with no claim that all first-step roots remain unique under perturbation. The auxiliary product gives zero inputs on 23, and at the new stationary product $D_0=-41/24$, $L_0=35/128$, so the strict quiet comparison follows as stated. The contact path still does not imply compatibility with one potential.

## A common strictly negative input

The final section at SHA-256 `c76c42e8749c816161bf84e538eb918d2505c00d014e16ad699be64fbb0fe71f` passes. At u the centered offers are $-1/10,-5/27,-3/4,-65/54$, and the passive row of 2 adds $1/2+1/8$ to its offer. Thus y has all coordinates strictly negative. At every next root the strict four-row inequalities on Gq force positivity of all hazards, $b/c<10$ and $b/a<3$ as claimed. Substituting these bounds in the offers leaves a strict positive margin in the final coefficient inequality. The auxiliary small product gives $D/t=(-7/10,11/5,0,0)$ and $Q_2/t^2=6/5>0$. Both the common-root crossing and the separate auxiliary inputs survive the perturbation because the latter's two zero equations are unchanged. This is a limitation even for tests sharing all four input minima at the same point. It does not give the corresponding property from every nonpositive starting state. In particular a stationary Nash input with a negative coordinate can sustain an exact loop.
