# Review of the balanced stationary test

I checked the [stationary paper](../notes/CODEX_PRICE_SIMPLEX__A_STATIONARY_TEST_INSIDE_THE_BALANCED_WITNESS_TWENTY_ONE_REGION.md) at SHA-256 `9693fbe87503eccc7e6c72cfdb31290f94beeafaf56adbda1d0d2237eccbbe3c`. The projected rectangle test and its unconditional positive box both pass.

* Clearing the rival blank and dividing the four waiting comparisons by $t/N$ yields exactly the two increasing quadratic solves and the two fields $A,B$. For fixed $t<3/4$ the $z=0,2$ face signs are strict. At a sufficiently low positive slice the $B=0$ set is confined near $z=3/5$ where $A>0$. Uniform continuation on the compact positive rectangle preserves the signs at every limit zero and at both vertical faces. In view of the finite semialgebraic component count, continuation of section degree gives one actual connected zero set joining the two slices.
* At $t=1/2$ and $z\ge1$ both numerical estimates use $0.1\cdot(1/8)\cdot2\cdot13=13/40$, giving $Y\ge40/11$ and the stated positive lower bound on $B$. At $z<1$ the $X,Y$ estimates give $(k-\lambda/2)t^2XY\ge25/21>1$. Hence all top zeros have strictly negative $A$, including when the rectangular price bounds are attained.
* The two normalized sure inequalities hold strictly with their failed signs at $(6,1/10,1/200,9/100,2/25)$. The stationary triple misses strictly, the root with $w=24$ lies above one and violates its quiet-$a$ bound, and the full/three-owner clock fails since its quiet-$b$ bound requires $v\le\lambda q$ there. Repetition of the proper four-owner stationary law supplies the original fixed target against behavioral deviations, with exact minimum rank from the separate three-owner theorem.

This is a review of ordinary mathematics. No Lean commands ran.
