# Independent check of the E3 crossed-plane corrections

**Pass** for the changes in [the thickening](../notes/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.md)
at SHA-256 `d81e048df5768ec97c5f4a328ba862a8331d7ebd5e0e87da739b1c1823b6b568`
and [its wrapper](../experiments/SINGLETON_SEMANTICS__E3_CROSSED_THICKENING.py)
at `f1a40d32d67d23402452a669d2eaf03fb8104af077b5ab833db810590ce416e0`.
This is a review of the isolated changes relative to the reviewed base
proof. I reran the Python stationary check, obtaining 205, 6, 234,
767. I inspected the C++ modifications and relied on the parent's
successful 1362-cell replay. No Lean check.

The order of the first four variables is X,Y,Z,W with physical
hazards $X,aY,bZ,W$. At that date the two changed raw offers are
therefore shifted by $b(R_1+1)XZW$ and $ab(R_3+1)XYZ$.
The condition on $-R_0$ gives each coefficient absolute value at
most one half as $ab=89/(-R_0)$. At the quiet dates the earlier
upper references are both $-1$, giving exactly 32 and 90 times
the respective rival triple probabilities. The formula for a quiet
prescribed value excludes its own offer. The interval coefficients
are added in both the center and the tube evaluations. Enclosing them
by the same interval does not identify their values since arithmetic
uses independent interval bounds. The floating predictor has no role
in the final inclusion tests.

For each fixed b,c,d the bridge computes signs for Z with those
same fixed parameters. This auxiliary path need not represent the
original prices at intervening a. Before freezing, the actual a
gives exactly the original prices. At the freeze point Z is zero,
so both added terms vanish. The actual player-2 grand offer can only
be smaller after a increases, while player 0's quiet guard was
already checked at zero. The other two guards use their fixed upper
bounds. Thus the monotonicity transition is valid throughout the
advertised box. The stationary check uses the correct orientation of
both grand endpoints, since the wait field decreases in the price.
