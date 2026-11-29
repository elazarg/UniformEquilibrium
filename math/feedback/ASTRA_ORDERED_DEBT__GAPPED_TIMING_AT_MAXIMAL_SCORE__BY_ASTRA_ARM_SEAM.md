# Review of original gapped calendars at score one

The [gapped timing theorem](../notes/ASTRA_ORDERED_DEBT__GAPPED_TIMING_AT_MAXIMAL_SCORE.md)
at SHA-256
`336ce1353ebe5b743f02023d29082af4bc66bda480794ee68af9e1bf9fc81ea7`
passes independent mathematical review. It consumes a sequence of
independent four-finite clocks with a genuine vacant date before the
earliest occupied date, gaps between occupied dates, vanishing reverse
gain, and first exit involving the other pair with probability tending
to zero. Either vanishing collision probability or one strictly
mate-favorable singleton-versus-pair comparison suffices. The score-one
source remains a hypothesis.

Delaying the positive mate by one date preserves any solitary win and
collects its mate's singleton instead of their pair on exactly that
pair's first exit. The gap prevents a next-date rival from joining a
formerly solitary exit. Other changed payoffs are charged to a reached
outside first exit. For any fixed deadline the earlier and later
clippings of the private draw reorder that draw and the deadline on
each sample. This proves the stated comparison for full regret. The
only potentially profitable earlier clip from the mate's solitary
exit into the pair uses the single tested cutoff, whose unconditional
solitary mass appears in (2). This is also why that inequality needs
only a bound on individual reached solitary masses.

I checked the smoothing step after deleting an arbitrary tester. If
\(p_t(j)\ge\delta\), put \(\alpha_k=\Pr(D_k=t)\) and
\(h_j=\Pr(D_j=t)\prod_{l\ne j,k}\Pr(D_l>t)\). Then
\(h_j\ge p_t(j)\ge\delta\), and independence of the original draws gives
\(\Pr(S=\{j,k\},\min D=t)=h_j\alpha_k\). Thus the *unconditional*
marginal mass of every other owner at this mark is at most
\(C/\delta\). There are at most \(1/\delta\) marks. Discarding rivals
at foreign marks therefore costs at most \(3C/\delta^2\) even when the
tester is the marked owner, or when deleting the tester greatly increases
live survival elsewhere. Large private hazards at unmarked dates near
absorption are left intact. The estimate supplies precisely the needed
uniform control for marked dates; an estimate charging an arbitrary
deleted-law collision only to its prescribed-law reach would not follow.

In a foreign marked block, an independent subdate index chosen also on
samples where the marked owner misses the block makes the two exterior
comparisons an actual convex combination of the old offers. Equality
has probability at most \(1/m\). These comparison choices remain on
the correct side of the tester's private draw except when that draw
itself occupies a foreign mark, already charged in the unconditional
bound. The preliminary blank supplies the earlier exterior comparison
even in the first block. These facts give (3) on complete one-sided
policies, independently of the tester's conditional live survival.

The degree-one complementarity construction supplies a nonzero solution
with at least two positive rates, since each singleton column has a
negative entry. For each tester the surviving rivals have positive
total rate. Against these independent clocks the displayed pure offer
has the claimed monotonicity or constancy. On rounding, each fixed test
has probability \(O(h)\) of meeting a rival in its one ambiguous mesh
cell. Pairwise rival coincidence after rounding is also \(O(h)\) by
conditioning on one arrival. Truncation at the common terminal cell
changes a tester's outcome only with a surviving rival tail or a mesh
coincidence. Thus all original one-sided tests, including Never, remain
covered in the finite approximants. This produces reverse-solvent
calendars under the stated degree hypotheses; it imposes no claim that
their first outcomes concentrate on the positive pair.

I inspected `sSup_range_quittingTerminalPayoff_update_eq_pureTime`
in [BehaviorPureTimeExtremality.lean](../../UniformEquilibrium/Quitting/Cycles/BehaviorPureTimeExtremality.lean)
and `quittingGame_exists_uniformEquilibriumPayoff_iff_terminalNash_all_errors`
in [TerminalUniformPayoffSelection.lean](../../UniformEquilibrium/Quitting/Terminal/TargetTail/TerminalUniformPayoffSelection.lean).
The clocks give centered terminal estimates with every deletion absorbing,
so restoring the signed own levels preserves those estimates and the
second declaration has the required quantifiers. No Lean command was run.
