# One private bit across disclosed rounds

[KFOL's disclosure question](https://github.com/elazarg/KFOL/blob/main/PROGRAMME.md)
asks what must survive two public boundaries if one secret persists.
For the model below the same answer works for any finite number of rounds.
Pass the public posterior **into** a continuation and a pair of conditional
payoff vectors **out**. Check all successor posteriors at a round together.
Even off path, separate continuations that pass these checks can be
combined into one sequential equilibrium.

This is an ordinary mathematical argument. It treats a different question
from [ex ante mixed Nash composition](MIXED_OPEN_GAMES.md). The one-informed
case is closely related to the two-type result of
[Fudenberg and Tirole](https://doi.org/10.1016/0022-0531(91)90155-W).
We allow several roles to share the very same bit. For general background
on consistency via relative tremble rates see
[Dilmé](https://doi.org/10.1007/s00182-023-00874-z).

## Model and a test with two releases

Nature draws $\theta\in\{0,1\}$ with a fixed full-support prior. A fixed
subset of roles sees $\theta$ throughout. All others see only public history.
Each round has public finite nonempty menus independent of the bit. Each
role commits once without observing the other current choices. Then the
whole tuple is disclosed. Subsequent menus and the finite tree depend
only on public history. Payoffs at a leaf may depend on the bit. Strategies
are behavioral, with independent draws conditional on information. No
other private memory, signals or shared random seeds cross a boundary.
A role can of course recall its own earlier actions, which are now public.

For a fair bit, let the first release be an independent fair $X$. At the
second release an informed role sends $Y=\theta\oplus X$. Compare this
with sending a fresh fair bit. All three pairwise laws of
$(\theta,X,Y)$ are identical in the two examples. Yet an uninformed role
guessing $\theta$ after both releases succeeds with probability 1 in the
first and at most $1/2$ in the second. The senders can have constant
payoff. Every public pair has positive probability in both examples.
The distinction is the posterior given the **whole** history.

## A local rule for consistent beliefs

Let $p$ denote the probability of type 1 at a public history, possibly
0 or 1. Write $s_i^d$ for role $i$'s current mixed action given type
$d$, with equal rows for an uninformed role. Put
$L_d(a)=\prod_i s_i^d(a_i)$. For $0<p<1$ and strictly positive rows,
all successor probabilities of type 1 are determined at once by

$$
q_a=\frac{p L_1(a)}{(1-p)L_0(a)+p L_1(a)}.
$$

**Local test.** Accept $(p,s,(q_a)_a)$ in the ordinary Euclidean closure
of this graph. The approximating rows need not be optimal. Keep the
information constraints on the rows throughout. This finite test can also
be written as polynomial conditions with quantifiers over reals by
cross-multiplying for positive rows and asking for a graph point within
every positive tolerance.

The joint test matters. Suppose two informed players both play 0 surely
in both types, and $p=1/2$. For positive perturbations, posterior odds
$O_a=q_a/(1-q_a)$ satisfy

$$
O_{11}O_{00}=O_{10}O_{01}.
$$

Since $O_{00}\to1$, posteriors tending to 1 at both $10$ and $01$
force the posterior at $11$ to tend to 1 too. Assigning beliefs
independently at all zero-probability tuples would miss this constraint.

**Gluing lemma.** For any accepted triple, the approximating rows can
be chosen along *any* prescribed sequence of incoming probabilities
$p_n\in(0,1)$ converging to $p$, with all the required successor limits.

**Proof.** Start with a witnessing sequence of probabilities and rows.
For interior $p$, replacing its probabilities by $p_n$ multiplies each
posterior odds by the same factor tending to 1, which preserves even
limits 0 and infinity.

For $p=0$ or $1$, pass to a subsequence whose incoming log odds tend
strictly monotonically to the corresponding infinity. For each large $n$,
bracket the prescribed log odds between two consecutive terms. Use the
interpolation fraction $\lambda\in[0,1]$ that gives those exact log odds.
For every action probability in every row interpolate the two corresponding
entries $u,v$ as $u^{1-\lambda}v^\lambda$, then normalize each row.

Both bracketing indices tend to infinity. Each interpolated entry lies
between its endpoints, so the rows converge to the required rows and
each normalizing sum tends to 1. Equal rows stay equal. Before normalization
the new log odds at **every** tuple are exactly the same convex combination
of the two old log odds there, by the product formula for $L_d$. After
normalization the change in log odds tends to zero. This preserves
finite limits and either infinite limit. An arbitrary finite initial
segment is harmless. $\square$

## The recursion

For each subtree and each incoming $p$, return a set of pairs
$(V^0,V^1)$ of payoff vectors conditional on the two types. Keep both
vectors even at $p=0,1$. A null type may be reached after a deviation
of a player who knows the bit. At a leaf return its two payoff vectors.

At a round choose rows $s$, posteriors $(q_a)_a$ passing the local test,
and one pair $(V_a^0,V_a^1)$ from each child at $q_a$. For a possible
action $b$ of role $i$, form

$$
U_i^d(b)=\sum_{a_{-i}}\left(\prod_{j\ne i}s_j^d(a_j)\right)
                         (V_{(b,a_{-i})}^d)_i.
$$

* For an informed role and **each** $d$, require $s_i^d$ to put mass only
  on maximizers of $U_i^d$.
* For an uninformed role require its common row to put mass only on
  maximizers of $(1-p)U_i^0+pU_i^1$.

Return the pair given by

$$
V^d=\sum_a L_d(a)V_a^d,\qquad d=0,1.
$$

**Theorem.** At the full-support root the returned pairs are exactly the
conditional payoff pairs of sequential equilibria of the serial commitment
implementation, in any commitment order. The ex ante payoff is
$(1-p)V^0+pV^1$. With winner indicators the two vectors give conditional
winner laws.

**Proof.** First consider a sequence of fully mixed profiles witnessing
consistency. Extract a subsequence on which the public posteriors converge
at every history, including histories with no uninformed mover. This is
possible since the tree is finite. At every round Bayes' rule gives one
point of the local graph for each member of the sequence. Conditional on
the bit, earlier hidden commitments in that round have their product law.
An informed mover knows the bit. An uninformed mover mixes those product
laws using the public posterior. Thus sequential rationality against a
one-action change gives exactly the stated maximization tests. Conditioning
on the tuple gives the displayed return equation, proving necessity.

Conversely, fix a complete collection of recursive choices. Start with
the constant sequence of true priors. Apply the gluing lemma at the root.
The resulting actual Bayes probabilities at each child now give that
child's prescribed incoming sequence. Repeat down the finite tree. The
rows at each index form **one** completely mixed profile. Every required
public posterior is its Bayes limit. The conditional product calculation
gives consistent beliefs inside each serial round as well.

To see why a player can also change its whole continuation plan, argue
backwards. An informed player knows its type and has an optimal continuation
for that type at every child. For an uninformed player, its own current
action probability cancels from the Bayes formula along the completely
mixed sequence. Whenever its opponents' tuple has positive conditional
probability given the current belief, the prescribed child posterior
therefore equals the Bayesian update from those opponents alone, even
if the player switches to a previously unused action. The inductive
optimality of the child plan applies at exactly that belief. Opponents'
tuples of conditional probability zero make no contribution. Hence the
current pure-action inequalities exclude any multistage improvement.
There are no further decisions during disclosure. $\square$

The recursion is compositional for these trees. Subtrees with identical
sets of pairs at every incoming posterior can be exchanged. The graph
of each such correspondence is compact and semialgebraic for fixed finite
payoff tables. Indeed the local closure has these properties, the support
tests are closed polynomial inequalities, and each step projects a closed
subset of a bounded product of compact sets. Semialgebraicity follows by
real quantifier elimination. The hidden bit may be shared, but each
additional private signal would require a new information model.

## Why a third type changes the proof

Here is a failure of the same local-closure rule with three types
$A,B,C$. It concerns consistency itself. Utilities may all be constant.
Start with a uniform prior. In round one an informed role sends $x$ only
in type $A$ and sends another symbol in both other types. Independently
an uninformed role plays a fair $L$ or $R$. Both $(x,L)$ and $(x,R)$
have limiting posterior concentrated on $A$. Under **every** completely
mixed perturbation, the two posteriors coincide exactly, because the
uninformed role's likelihood cancels.

At either history let the informed role send $e$ in types $B,C$ and
another symbol in $A$. Require belief concentrated on $B$ after $(x,L,e)$
and on $C$ after $(x,R,e)$, as observed by a subsequent uninformed
mover. Separately these are feasible local limits. On the left give
$B,C$ incoming masses $t,t^2$ and give $e$ probability $t^3$ in $A$,
$1-t$ in $B,C$. On the right exchange $t$ and $t^2$. For the other
symbol both posteriors converge to certainty of $A$. Complete the other
histories by any consistent perturbation there.

A common sequence would require the same incoming $B:C$ odds on both
sides. The likelihood ratio of $e$ under $B$ versus $C$ tends to 1 at
both histories, so the same odds would have to approach both infinity
and zero. This is impossible. A single limiting posterior loses relative
rates inside a set of two null types. One bit has no such pair.

## A larger interface for arbitrary finite private types

The three-type example suggests a repair. Pass both the order of vanishing
and the leading coefficient of each state's probability. This is a recursive
form of the [power-sequence characterization of consistency](https://doi.org/10.1007/s00182-023-00874-z).
Here is a direct derivation for disclosed rounds.

Let nature draw a finite state $d$ with positive prior $\pi_d$. Each
role sees a fixed private signal $z_i(d)$, allowing arbitrary correlation
between roles. Otherwise retain the public menus and disclosure rules.
Carry a list of unnormalized weights $c_d t^{r_d}$ into a round, with
$c_d>0$ and nonnegative integer $r_d$. Start with $(\pi_d,0)$ for each
state. The parameter $t$ tends to zero through positive values.

* For each signal of a role, restrict the list to the corresponding cell
  of states. Retain the states of **least** exponent in that cell and
  normalize their coefficients to obtain the role's belief. This also
  defines beliefs at signals of limiting probability zero.
* Choose one mixed row per role and signal. Give a positive action
  probability $s$ the term $s t^0$. For a zero action choose $b t^k$
  with $b>0$ and a positive integer $k$. Use the same choices for every
  state with that signal in the same row.
* Pass to child $a$ each state's weight multiplied by the terms for
  the chosen actions in that state. The child returns one payoff vector
  per state. Check the previous maximization rule using the belief
  conditional on the role's signal, and return the same statewise
  expectations as before.

**Claim.** This recursion gives exactly the sequential-equilibrium
conditional payoff vectors at the root.

**Sufficiency.** At each $t$ normalize the terms within each action row.
All row sums tend to 1, so these are fully mixed profiles with the stated
leading terms. At every history, state reach weights are asymptotic to
the transmitted terms. Normalizing inside a signal cell gives precisely
the stated beliefs. Hidden commitments are again independent given the
state. The player's own probabilities are common to every state in its
cell and cancel exactly under perturbation. The previous backward
optimality argument applies.

**Necessity.** Fix a consistent assessment and a sequence witnessing it.
By subsequence take limits of the state distributions conditional on
every public history and signal cell. Index the finitely many zero action
entries of the limiting profile by $j$. Write $x_j^n$ for minus the
logarithm of the corresponding perturbed probability, so $x_j^n\to+\infty$.
The unnormalized reach weight at a history in state $d$ is

$$
(K_d+o(1))\exp(-m_d\cdot x^n),
$$

where $K_d>0$ is the prior times the positive limiting factors and $m_d$
counts the zero entries on this path. Both depend on the history.
Within each cell compare every state with one reference state of positive
limiting conditional probability. For the other surviving states the
log ratios give finite limits of $(m_d-m_{\rm ref})\cdot x^n$. For the
vanishing states these expressions go to positive infinity. Collect all
histories and cells to get $A x^n\to u$, $B x^n\to+\infty$ componentwise.

Choose $z$ with $Az=u$, possible because the image is closed. A linear
right inverse on that image gives corrections $e^n\to0$ with
$Ae^n=Ax^n-u$. Thus $x^n-z-e^n$ lies in $\ker A$ and eventually has
strictly positive coordinates and strictly positive image under $B$.
Since $A$ is an integer matrix its kernel has a rational basis. Approximate
there by a rational vector preserving the strict signs and clear
denominators to obtain an integer vector $k>0$ with $Ak=0$, $Bk>0$.
Use terms $\exp(-z_j)t^{k_j}$ for the zero entries. They reproduce
all the finite log ratios and all the vanishing ratios simultaneously.
This proves necessity. $\square$

The extra parameters certify a common perturbation across different
branches. They are unnecessary for the binary interface by the gluing
lemma. No bound on the exponents independent of the game is assumed.

## When the secret is eventually disclosed

Suppose the whole state becomes public after at most $D$ rounds and
the game then enters a finite stochastic game with public monitoring
chosen by state and public history. Attach its fixed uniform payoff to
that leaf, for each state. Choose any sequential equilibrium of this
finite prefix with those terminal rewards. Existence follows from the
[finite perfect-recall theorem of Kreps and Wilson](https://doi.org/10.2307/1912767).
Its ex ante payoff is a uniform equilibrium payoff of the entire game.

Indeed, after disclosure the continuation of every unilateral deviation
is a legal deviation in the corresponding tail. Before disclosure its
restriction is a legal prefix deviation, with no advantage in expected
terminal target. Thus the [public gluing estimate](MIXED_OPEN_GAMES.md#public-interfaces-and-stochastic-continuations)
applies unchanged, including the bound $3\delta+4MD/n$ on deviation gain.
Only the tail estimates require public monitoring. This argument leaves
open what can be guaranteed when private information persists throughout
an infinite stochastic game.
