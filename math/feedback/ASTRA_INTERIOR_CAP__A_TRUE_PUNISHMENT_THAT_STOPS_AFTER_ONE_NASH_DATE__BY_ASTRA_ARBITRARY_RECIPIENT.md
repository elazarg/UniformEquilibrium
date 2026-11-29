# Review of the physical punishment example

I checked the [punishment example](../notes/ASTRA_INTERIOR_CAP__A_TRUE_PUNISHMENT_THAT_STOPS_AFTER_ONE_NASH_DATE.md)
at SHA-256 `57a3ee75c9106ccfc46fd3d3179a4d299e75b85269b90544c5efa4f71d583ac7`.
The obstruction holds for the actual full best-reply caps of the
stated finite schedule on every one of the 21 singleton sign classes.
The constructed game also has the claimed exact stationary equilibrium.

In the printed representative tuples, every row has at most two
positive off-diagonal entries and the first row has precisely one.
There are thus at least five negative entries. If every selected
most-negative donor had only its selecting recipient negative, the
four donors would be distinct and each of the four columns would
have only one negative entry. This gives the specified $j,p,b$.
The uniquely designated predecessor of $j$ is $p$. Thus $p$ loses
$h$ by joining its singleton, $b$ gains $h$, and the copy owner $c$
loses $h$. A refusal of $j$ on date one reaches a certain foreign
singleton on date two, whose passive and participating rewards for
$j$ are strictly negative in native units. This verifies all four
literal caps and identifies the sole positive regret.

For the lower bound on $p$'s original punishment value, use a
deterministic finite deadline $n$ against arbitrary private rivals.
The probability that at least one rival has its first private stop
at $n$ is at most the sum of the corresponding marginal atoms, which
tends to zero. This bounds all possibly harmful ties with $p$. The
passive reward on any earlier first exit is at least $G_{pj}$ and
stopping alone is worth native zero. All original payments on this
deviation include the row shift, even on the branch where the rivals
never quit. The fixed $j$ schedule realizes the matching upper bound.
Its delayed clocks keep every unilateral replacement absorbing.

At any proposed sure head, walking from the sure hazard in the
predecessor direction forces each other owner's Boolean response
to be pure. With two sure quitters the parity of three opposite
requirements is inconsistent. A sole sure owner leaves an opposite
recipient distinct from it and its predecessor who strictly wants
to join. This reasoning is independent of the blank continuation.
At the actual cap vector, any actor with its designated rival
waiting faces the strictly positive comparison of $h$ whenever some
other rival quits, and the weakly nonnegative blank comparison if
its own cap is nonpositive and it is an opposite owner. This gives
the claimed contradiction for one actor, and then forces three
distinct designated rivals to be active on every Nash head.
Compactness and the absence of sure heads bound joint rival exposures
and survival in the directions used by the proof.

On the large positive default box the stage residual is exactly
$D_i-H_i(y_i+d_i(\varnothing))$. From any persisting nonblank Nash
root one can fix an active index along a subsequence. The bound
$K H_i=O(1)$ provides a limiting sure rival $t$. Since $t$ is
eventually active, the same bound holds for $t$. For each limiting
nonsure player the product identity in the proof gives $K H_k\to0$.
Passing the finite-root action inequalities to the limit therefore
gives the Boolean comparisons at every nonsure owner. At sure
owners the correction favors Wait, so the requisite Quit comparisons
also pass. This excludes every such sequence by the same parity
argument for the Boolean cycle. In particular the unique root there
is blank for every sufficiently large fixed $K$.

For words with vanishing total error, take a compact neighborhood
of the first-date image that retains the strict small-row Wait
advantages and the positive error bound on all large rows. In it,
the loss from any owner's positive hazard is at least a constant
times that hazard at small rows. Uniform boundedness of stage
rewards and defaults bounds the change of each coordinate by a
constant times total hazard. A first exit would therefore consume
a fixed amount of error, irrespective of word length. The product
survival of the small later rows tends to one by the union bound.
Copying the prescription through the word and deviating at the
original tail retains the claimed strictly positive regret. This
argument uses the annotated values only to estimate errors in the
word and never identifies its imperfect annotations with actual caps.

Finally the constructed table adds $K$ to both head actions whenever
at least two rivals quit, exactly the bonus event of the cited
stationary theorem. Two nonadjacent opposite owners each gain $h$
when joining the other's singleton, so the theorem's mutual-contact
hypotheses hold. Its exact stationary equilibrium and the failure
of this specific family of punishment-based prepends concern the
same completion. This is an ordinary mathematical review. I ran
no Lean command.
