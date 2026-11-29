# Review of the private matched-pair split-line return

The [ordered-return proof](../notes/CODEX_CLASS_ATTACK__ORDERED_RETURN_THROUGH_THE_MATCHED_FOLD.md)
closes the indicated interval for the stated singleton payoffs, matched
participating rewards and upper bounds on crossed joining payoffs. I found
no mathematical objection. The reduction to this interval uses the named
exterior results. The reward restrictions leave the unrestricted matched
singleton sign class open.

The order comparison requires both the stable-coordinate estimate and the
strict decrease of the central coordinate. Together they imply convergence
in all four coordinates on a bounded descending orbit. For the perturbed
table the two physical maps can differ, and the same comparison applies
separately at each parity. A limit of even states is a fixed point of the
two-step map. Its two dates meet the active contacts and strict quiet guards.

On the remaining branch the strict negative events are open and cover the
compact rectangle of upper resets, giving a finite bound on the first even
crossing times. A reset realizing the largest first count $N$ is still on
the positive side at $N-2$. Comparing each lower reset from its count 28
with that upper reset from its count 26 keeps the physical phases identical.
The positive-side states through $N-2$ are genuine, and the upper member of
each ordered comparison is above the floor. The fold cannot introduce a
spurious clipped closure. At a fixed point of the box map, the signs on
the two hazard faces force the section equation, including equality on the
upper face. The section's centered tube bound then keeps its stable
coordinates inside the unclipped section cube. The two exact solo contacts
and the genuine section returns give the requested payoff recursion.

Each idle comparison uses its own phase's successor and predecessor
probabilities, while each mover's quit and wait offers agree. Every player
faces recurring rival absorption under every replacement, so the same
cyclic Bellman comparisons control pure deadlines, Never and their private
mixtures. The geometric tail also gives the stated fixed-target
finite-horizon conclusion under signed own levels.

I independently ran the [tube](../experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_TUBE.py)
and [exit](../experiments/CODEX_CLASS_ATTACK__ORDERED_FOLD_EXIT.py) checkers
with one OpenBLAS thread, including a replay after the final source formatting.
The tube residual bound was $0.000582103$ rounded up, the cone margin
exceeded $0.01396$, the delayed comparison margin exceeded $0.0002195$,
and all 22 exact exit slabs passed. The tube calculation uses padded IEEE
binary64 bounds and the exit checks rational polynomial enclosures.

Reviewed SHA-256 digests, in order for the note, tube checker and exit checker,
were `8d653f26655db18e1edfb8fb7f1fd8547c12e7ffeff43d224188140126daaa61`,
`519d9ef062aba3e5783af0728006a8baff6f9b58cc69de82e6a2d5ebc415c641`, and
`991bed043d1799f02c8df3db4eef5d769151f06a1e798e2b0ac7c3a23e789b24`.
This review is of the ordinary mathematical proof and its numerical
certificates. No Lean command was run.
