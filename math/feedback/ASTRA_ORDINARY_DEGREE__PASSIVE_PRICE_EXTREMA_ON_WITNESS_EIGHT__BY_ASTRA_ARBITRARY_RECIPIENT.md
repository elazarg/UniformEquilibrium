# Independent review of the signed joining cone

I checked the section “A signed cone of joining prices with the other eight
rewards unrestricted” of the [ordinary-degree note](../notes/ASTRA_ORDINARY_DEGREE__PASSIVE_PRICE_EXTREMA_ON_WITNESS_EIGHT.md)
at SHA-256
`5136e4e6ff7d222985ab0af0a66a212e649165964f2044f7851871b95f1f6b35`.
The stated signed cone gives an original uniform-equilibrium payoff for
all choices of the eight remaining centered higher rewards of 3. This
review covers that section and its cited outer-sector comparisons.

On the single three-player date, the actual offer to 3 is
$\lambda[\beta x-y+(\gamma-\beta+1)xy]$. The displayed rational ratio
annihilates it for either sign of $\lambda$. Independently expanding its
passive numerator gives $x-6y/5+(k+1/5)xy$ and therefore the stated
solo-2 probability to make the head Wait worth zero. Player 2 waits for
$T=x+3y-5r>0$ against its immediate $-T$, since $p=T/(5+T)$ gives it
zero value through the two-solo continuation. Each core's forced offer
and its Wait continuation through the two solo blocks give exactly the
two field components after division by the positive $x$. At a zero the
required continuation following the head is positive in both core
coordinates. The intermediate values across solo 3 are positive as
well. Player 3's nonnegative solo-2 value and player 2's nonnegative
solo-3 interpolation cover the other quiet comparisons.

The [checker](../experiments/ASTRA_ORDINARY_DEGREE__W8_SIGNED_JOINING_CONE.py)
at `9796b3d3cbf9771b399fe31d60fbdac47f836ea42ff785ce44a74002e7a5828d`
implements the two derivatives by rational product and quotient rules.
Its [interval arithmetic](../experiments/ASTRA_TRIPLE_ARM__ONE_ROW_PRICE_BOX.py)
at `2624b59833d1573da06f992a08abaf47b3a8397e7ff42f4255be2423a4b6f50f`
encloses all four endpoint products and checks every divisor's positive
lower bound. The center and matrix derived from floating point are
rationalized before every enclosure or determinant test. The error
expression uses the proper radius in each derivative column of
$I-A\,DB$. The mean-value estimate proves the claimed self-map
componentwise for each fixed parameter. Since the tested matrix is
nonsingular, Brouwer supplies a simultaneous zero of the original field.
The 700 contiguous closed intervals cover the entire passive-price
strip, each retaining the full two ratio intervals. I reran
`python3 -B math/experiments/ASTRA_ORDINARY_DEGREE__W8_SIGNED_JOINING_CONE.py`,
which verified all 700 strict half-radius bounds.

For the two unbounded passive-price tails the diagonal offer divided by
its hazard has the indicated endpoint signs. A nonpositive scale uses
the nonnegative-offer return. At positive scale the lower passive tail
uses the nonpositive-offer simplex. The upper passive tail has opposite
stationary comparison signs near zero and at the first sure endpoint,
including equality there. The signed line proportional to $(5,-3,3)$
is the middle ratio $(5/3,1)$ with a rescaled real multiplier. Geometric
rival absorption on each selected calendar covers every private
deadline and Never, restores arbitrary signed original own levels,
and gives the finite-horizon conclusion at the selected, fixed target.
The seven passive or joining higher prices involving player 2 have no
role on the common mixed date. Any exceptional solo microdate faces
bounded literal rewards for each fixed table. This is ordinary mathematical
review. I ran no Lean command.
