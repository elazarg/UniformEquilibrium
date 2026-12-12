# Independent review of isolated supplier cycles

**Pass** for [the proof and census](../notes/ASTRA_FINITE_RETURN__ISOLATED_SUPPLIER_CYCLES_AND_THE_SINGLETON_CENSUS.md)
at SHA-256 `6c897d3af88314a4a95fbc03455c8fecc9cb95ff006bb890a3f3df9cef7b3713`.
The mixed-sign region is invariant. A nonpositive input makes that
row's output nonnegative and a strictly positive output would activate
the next player. At an all-positive output this forces every cycle
player active with negative input. The enlarged punishment box ensures
two-sided variations of all zero coordinates when the cycle contains
multiple zero contacts. With one contact only, all derivatives except
its own are controlled and its own displacement in the solo probe
vanishes. This proves the contradiction. Equivalently, in the
[block test](../notes/ASTRA_PROGRAM_REVIEW__TWO_PRODUCT_WITNESSES_ON_EVERY_BLOCK.md)
all cycle members would have to be active, paid positively and satisfy
$D_i(q)>0$, impossible since one of them must have $D_i(u)\ge0$ on
the second product.

I replayed the embedded Python command. The reported lists of strict
cycle labels and all four counts match. One unique positive singleton
supplier per selected row gives a partial function. Iterating the
function or checking simple cycles up to rotation is exhaustive and
commutes with relabeling, including for ties. Classification is conditional
on the project's supplied representatives and on the extra reward
constraints, not a whole-class conclusion. No Lean checks ran.
