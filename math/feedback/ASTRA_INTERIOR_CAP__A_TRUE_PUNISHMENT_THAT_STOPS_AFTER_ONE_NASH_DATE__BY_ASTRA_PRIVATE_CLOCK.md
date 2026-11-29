# Review of the two successive punishment minima

I checked the last two subsections of the
[physical punishment note](../notes/ASTRA_INTERIOR_CAP__A_TRUE_PUNISHMENT_THAT_STOPS_AFTER_ONE_NASH_DATE.md)
at SHA-256 `da78aeb34dc75d84a90366d8247d7c448b100269f00e2563dc7116257274c74a`.
Both minima and the exclusion of all sure openings hold after the two
specified reward changes. The second minimization is over the closed
carrier and can be witnessed by an approximating sequence. No Lean
check was part of this review.

Write the successor cycle as $p,j,b,c,p$, with only $c$ copying. If $j$
is sure and $b,c$ both wait, $b$ strictly wants to join. Otherwise $p$
strictly waits, since all events containing $j$ and another rival cost
$h$ to join and at least one has positive probability. Then $c$ must
wait and $b$ must quit, so $j$ strictly prefers Wait. If $j$ is below
one and $c$ is sure, $b$ waits and $j$ must quit. If $b$ is sure, $j$
waits, $p$ quits, $c$ quits, and $b$ wants to wait. The only remaining
possible sure owner $p$ forces $c$ to copy. These contradictions hold
at arbitrary continuations. The enlarged positive increment of $j$
against singleton $p$ preserves each implication, including those
where the probability of that singleton is nonzero.

For a finite deadline of $p$, the original row shift contributes its
full singleton level even when all rivals choose Never. Sending this
deadline to infinity therefore bounds the cap below by the expected
native passive receipt, with native zero on rival silence, plus the
shift. At the first minimum every unit of probability on anything
except a cheapest rival singleton must vanish by the strict finite
reward gap. In a limit of first-date product rows there can be at most
one active rival. A blank row offers zero immediately. A cheapest
donor besides $j$ offers $q(g+h)>g$ immediately, and $j$ offers $qg$.
The only possibility at the minimum is $j$ sure and $b,c$ waiting.
Changing row $j$ has no effect on this part.

In the first variant, fixing $p$ to its waiting best reply makes $j$'s
lone first-date quit available. The hostile second-date donor caps $j$
at the same amount. In the second variant, allowing limiting first
hazard $a$ of $p$ makes $j$'s immediate native offer $aA$. This identifies
$a=0$ at a second minimum of zero. To see that the second value is zero
even when $p$ is the only hostile donor, a uniform choice of its date
over the next $N$ dates has at most $1/N$ chance of matching a fixed
test of $j$. Earlier donor stops cost $j$ money and earlier lone tests
pay zero. Thus the cap is between zero and $\max(0,A)/N$ in that case.
Against the limiting sure $j$, the other players' pure-date payoffs
after the opening differ from its passive singleton by at most a
constant times the probability of surviving it or seeing an additional
rival quit. Their caps and the entire prescribed payoff follow.

In the stage arguments the modifications preserve strict joining
preferences when the designated rival is absent and some other rival
acts. The bound on the expected extended increment remains uniform in
the large passive bonus $K$ once $A$ is fixed. The limit used to
exclude large-box roots still satisfies the modified finite Boolean
game's Nash inequalities with a sure owner, excluded above. Compactness
then supplies the same small-error bounds for inputs converging to the
selected vector. For the separate stationary result, the two increments
of $p,b$ at one another's singletons both remain $h$, as required by
the [coalition bonus theorem](../exports/CONTACT_PRESERVING_COALITION_BONUS_UNIFORM_EQUILIBRIUM.md).
