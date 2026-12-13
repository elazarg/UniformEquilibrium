# What has to cross the boundary of a mixed open game?

A decision can prefer action 0 in one state and action 1 in another. Knowing
**every** pointwise best response still need not tell us what to do before
learning the state. This is an obstruction to the proposed category of mixed
open games, even with ordinary utility maximizers and linear payoff maps.

This note gives mathematical arguments in three steps.

1. [An impossibility result](#two-bits-rule-out-a-change-of-lifting-alone)
   isolates which requirements conflict.
2. [A construction with joint laws](#a-category-with-random-contexts)
   gives associative sequential and parallel composition, with a sharp
   simplification for expected utilities.
3. [Public interfaces](#public-interfaces-and-stochastic-continuations)
   allow the same player to move again and admit uniform stochastic-game
   continuations. A [separate argument](PERSISTENT_PRIVATE_BIT.md) treats
   sequential equilibrium when a private bit survives the interface.

These are ordinary proofs. The Lean verification in the
[Schiffner audit](../audits/SCHIFFNER_UNIFORM_EQUILIBRIUM.md) concerns the
closed stochastic games used in step 3.

## Two bits rule out a change of lifting alone

Write $G\,;H$ in order of play. In
[Ghani, Kupke, Lambert and Nordvall Forsberg](https://arxiv.org/pdf/2009.06831),
a game $(X,S)\to(Y,R)$ has pure strategy set $\Sigma$, play $P(\sigma,x)\in Y$,
coplay $C(\sigma,x,r)\in S$ returning a value upstream, and a set
$E(x,k)\subseteq\Delta\Sigma$ of accepted laws for every input $x$ and
continuation $k:Y\to R$. We use finite nonempty strategy and forward sets
and finite-support probability laws. Backward values can be real vectors.

In Definitions 11–12 a later strategy law is assembled by averaging laws
accepted at individual histories, with convexification, then made independent
of the earlier strategy. [KFOL's source review](https://github.com/elazarg/KFOL/blob/main/README)
and the [archived counterexamples](https://github.com/elazarg/GameTheory/tree/v1-final/GameTheory/Languages/OpenGame)
show that the proposed unit and associativity laws fail. For example, two
indifferent decisions admit products. Prepending the identity can convexify
these products to include the fair mixture of $00$ and $11$.

**Proposition.** No choice of sequential composition satisfies all of the
following requirements.

* Games with identical $\Sigma,P,C,E$ up to strategy relabeling are
  interchangeable in composites. The unit laws, associativity and tensor
  interchange hold under the canonical identifications. Interchange means
  $(G\otimes J)\,;(H\otimes K)=(G\,;H)\otimes(J\,;K)$.
* Tensor with identity passes the other wire through. Two decisions in
  parallel use independent mixed Nash best responses, as in Definition 5.
* Postcomposing by an always-accepting, one-strategy wire with identity
  play and backward map $L(y,r)$ just substitutes $y\mapsto L(y,k(y))$
  in the test and $L(y,r)$ in coplay at the played output $y$.

Here tensor with an identity tests the decision at the supplied fixed
input on the other wire, as in Definition 5. The last rule is needed only
for positive linear rescalings of one coordinate.

**Proof.** Write $I=(1,1)$ and $A=B=(\{0,1\},\mathbb R)$. Let
$D:I\to A$ and $F:I\to B$ be binary decisions. The strategy is the action,
play reveals it, coplay is trivial, and a law is accepted iff it maximizes
expected reward. Suppress product unitors and put

$$
G=1_I\otimes F,\qquad H=D\otimes 1_B.
$$

At input $b$, $H$ plays $(a,b)$, returns the second reward upstream and
tests $D$ on the first reward. The strategy of $D$ is a single bit, with
no access to $b$. Let $W_w$ be the wire on $A\otimes B$ with backward map

$$
L((a,b),(r,s))=(w_b r,s),\qquad w_0,w_1>0.
$$

For every fixed $b$ and every $k$, scaling all of $D$'s rewards by the
same positive constant preserves its entire maximizing set. The scaled
coordinate is discarded by coplay. Thus $H\,;W_w=H$ in all four fields.
Interchange and the unit laws give $G\,;H=D\otimes F$. Consequently

$$
(D\otimes F)\,;W_w
= G\,;(H\,;W_w)=G\,;H=D\otimes F.
$$

Test this equality at $k(a,b)=(\mathbf 1_{a=b},0)$, with $F$ fair.
That law is optimal for $F$ throughout.

| Weights | Reward for 0 | Reward for 1 | Optimal laws for $D$ |
| --- | ---: | ---: | --- |
| $(1,1)$ | $1/2$ | $1/2$ | all |
| $(2,1)$ | $1$ | $1/2$ | only $\delta_0$ |
| $(1,2)$ | $1/2$ | $1$ | only $\delta_1$ |

This contradicts the equality. Play reveals the pair of strategies, so
no other play-preserving relabeling can remove the discrepancy. $\square$

**How much was lost?** Let $F$ have any finite action set with a fixed
full-support law $\mu$ and zero reward. Two positive weight vectors give
the same best responses to every first reward table iff they are
proportional. A common factor cancels. Otherwise choose two states $b,c$
with different ratios $w_c/w_b$ in the two tables. Pay action 0 only at
$b$ and action 1 only at $c$. Choose the ratio of those two positive
prizes strictly between the two thresholds $\mu_c w_c/(\mu_b w_b)$.
The strict best response reverses. Already one hidden bit therefore
requires distinguishing a continuum of relative scales.

## A category with random contexts

Keep the pure strategy, play and coplay data. Let the test take a
finite-support **joint law** $\rho$ of $(x,k)\in X\times(Y\to R)$.
It returns a subset of $\Delta\Sigma$. A context is sampled independently
of the strategies inside its game. A pure strategy can be a complete
observation-dependent plan. Which inputs that plan can use is part of
the definition of play.

Here are the operations. Each composite has product strategy set and
accepts exactly the product laws $\mu\otimes\nu$ for which both factors
pass their respective tests below. All samples on the right use the same
outer context draw and independent $\sigma\sim\mu,\tau\sim\nu$.
Write $P_G^\sigma(x)=P_G(\sigma,x)$ and likewise for $C$.

**Sequence.** For $G:(X,S)\to(Y,R)$ and $H:(Y,R)\to(Z,T)$, play is
$P_H^\tau(P_G^\sigma(x))$ and coplay is
$C_G^\sigma(x,C_H^\tau(P_G^\sigma(x),t))$. Test each factor against the
law of its displayed pair.

$$
\begin{aligned}
G &: \quad (x,\ y\mapsto C_H^\tau(y,k(P_H^\tau(y)))),\\
H &: \quad (P_G^\sigma(x),\ k).
\end{aligned}
$$

In the first line one draw of $\tau$ specifies the whole function of $y$.

**Tensor.** Play and coplay are componentwise. With outer draw
$((x,x'),k)$ and $J$ the second game, the two pairs are

$$
\begin{aligned}
G &: \quad (x,\ y\mapsto \pi_1 k(y,P_J^\tau(x'))),\\
J &: \quad (x',\ y'\mapsto \pi_2 k(P_G^\sigma(x),y')).
\end{aligned}
$$

Identity and product rearrangements have one always-accepted strategy
and rearrange the backward coordinates by the inverse permutation.

**Proposition.** These operations give a symmetric monoidal category
upon identifying games by strategy bijections preserving play, coplay
and acceptance in every random context.

**Proof.** Relabeling commutes with the pushforwards in the formulas.
Under either bracketing, independence at every binary node is equivalent
to the product of all leaf marginals, since the intermediate factors
are uniquely recovered by projection. To test a leaf one may draw the
outer pair and all other leaf strategies once. Indeed, the pair passed
to any subexpression uses only strategies outside it, hence is independent
of all the strategies still to be drawn inside it. Induction gives this
sampling description for every leaf, including for tests nonlinear in
the law.

For three games in sequence the input at each leaf is the preceding
composition of plays. The continuation is the successive substitution
of the later plays and coplays, since pulling $k$ back through two fixed
strategies gives the same function as pulling it back through their
composite. For three games in parallel the continuation inserts the
other two played outputs and projects the relevant coordinate. Both
descriptions are pointwise independent of parentheses.

For interchange compare $(G\otimes J)\,;(H\otimes K)$ with
$(G\,;H)\otimes(J\,;K)$. Suppress the sampled strategies and put
$v=P_K(P_J(x'))$. In both diagrams the first branch sees

$$
G:\ (x,\ y\mapsto C_H(y,\pi_1 k(P_H(y),v))),\qquad
H:\ (P_G(x),\ z\mapsto \pi_1 k(z,v)).
$$

Swapping branches gives the other two pairs. Thus all four tests agree
before averaging. Play and coplay agree by componentwise substitution.
The identity adds a singleton factor and leaves the other test unchanged.
Permuting or regrouping wires permutes or regroups precisely these same
coordinates, giving naturality and the usual product coherence laws.
$\square$

**Economic interpretation.** For a decision with scalar reward accept
the laws maximizing $\mathbb E_{(x,k),\sigma} k(P^\sigma(x))$.
Parallel decisions with one owner each give ordinary mixed Nash at a
fixed payoff table. More generally, in a finite circuit of such decisions
with distinct owners and deterministic wiring, replacing one owner's
plan fixes the upstream inputs and changes play through that leaf.
Substitution gives that owner's payoff for each replacement, provided
the wiring delivers its utility to that leaf. Thus the leaf tests are
exactly the strategic-form Nash inequalities. Two decisions controlled
by one owner can require a joint deviation test. Sequential rationality
at unreachable histories also requires extra tests.

An arbitrary old test can be extended, for real vector rewards, by
requiring it at every positive-mass $x$ with continuation
$y\mapsto\mathbb E[k(y)\mid x]$. This agrees on point contexts and
recovers Definition 5 for a tensor of two such extensions at a point.
Reapplying that extension to a composite after forgetting its random
tests would lose the distinction in the proposition. In particular,
$H\,;W_w$ and $H$ now differ at a fair input with the matching payoff.

[Bayesian open games](https://pure.strath.ac.uk/ws/portalfiles/portal/177337420/Bolt_etal_Compositionality_2023_Bayesian_open_games.pdf)
already use joint distributions over hidden states and observations,
with stochastic continuations and a separate categorical construction.
Here one can regard the sampled function as a hidden state. The proof
above works directly with independent mixtures over deterministic
strategies. It assumes no equivalence of the two categories.

### Exactly what an expected-utility test needs

Suppose backward spaces are finite-dimensional real vector spaces,
coplays are affine in the backward value, and primitive tests depend
on the context only through

$$
m_x=\Pr(X=x),\qquad U_{xy}=\mathbb E[\mathbf 1_{X=x} k(y)].
$$

**Sufficiency.** This dependence is closed under both operations. For a
sequence write $C_H^\tau(y,t)=A_{\tau y}t+b_{\tau y}$. The first game
retains $m$ and gets the table

$$
U^G_{xy}=\sum_\tau\nu_\tau
 (A_{\tau y} U_{x,P_H^\tau(y)}+m_x b_{\tau y}).
$$

For the second game sum $\mu_\sigma m_x$ and $\mu_\sigma U_{xz}$ over
$(\sigma,x)$ with $P_G^\sigma(x)=y$ to obtain $m^H_y,U^H_{yz}$.
For the left tensor factor, marginalize $m$ and use

$$
U^G_{xy}=\sum_{x',\tau}\nu_\tau\,
\pi_1 U_{(x,x'),(y,P_J^\tau(x'))}.
$$

The other side is symmetric. No conditional distribution at a zero-mass
input is required.

**Necessity for this class of probes.** Allow a binary decision in parallel
with the input wire, followed by arbitrary deterministic affine wiring.
For any $x_0,y$ and affine scalar function $f$, play the constant $y$.
Return a constant upstream on the input wire. Pay the decision zero for
action 1 and $\mathbf 1_{x=x_0} f(r)-t$ for action 0, where $r$ is the
backward value. Varying $t$ reads the expectation of
$\mathbf 1_{X=x_0}f(k(y))$ by a best-response threshold. The constant
function 1 reads $m_{x_0}$ and coordinate projections read $U_{x_0 y}$.
Any two distinct tables are separated by a strict choice. Thus equality
of these tables is exactly indistinguishability by the stated probes.

## Public interfaces and stochastic continuations

[Schiffner's theorem](../audits/SCHIFFNER_UNIFORM_EQUILIBRIUM.md) supplies
uniform payoffs for closed finite stochastic games with public monitoring.
The useful interface is a payoff **and a bound against replacement of the
whole plan**, indexed by the publicly observed outcome. The degree argument
is needed inside the existence proof. It gives no rule for recovering
discarded beliefs.

For a fixed profile on a finite public tree of simultaneous moves, let
$p_i$ be the prescribed expected terminal payoff and $b_i$ the best
payoff against fixed opponents. Include any public chance draw in the
next history $(h,a,t)$ after action tuple $a$ and signal $t$. Then

$$
\begin{aligned}
p_i(h)&=\sum_{a,t}\sigma(a\mid h)P(t\mid h,a)p_i(h,a,t),\\
b_i(h)&=\max_{a_i}\sum_{a_{-i},t}\sigma_{-i}(a_{-i}\mid h)
                    P(t\mid h,a)b_i(h,a,t).
\end{aligned}
$$

Conditioning gives the upper bound. A player can choose a maximizing
action and combine the separate best replies at every disclosed child,
giving the reverse bound. This works for repeated owners. A private bit
can invalidate the combination step. Guessing a fair hidden bit succeeds
with probability $1/2$, while maximizing separately at the two bit values
would report 1.

**Gluing proposition.** At every leaf of a public tree of depth at most
$D$ attach a finite stochastic game on the same players, with a specified
public initial state. Bound all absolute stage rewards by $M$. Use the
fixed uniform target of each tail as the terminal payoff table for the
tree. Choose a mixed Nash equilibrium at every public node by backward
induction, including off path. Its root value $v$ is a uniform equilibrium
payoff for the whole game.

**Proof.** Fix $\delta>0$ and choose a single profile in each tail for
accuracy $\delta$. Take the maximum $N$ of their thresholds. For
$n\ge D+N$, after any history ending the prefix, prescribed tail payoff
is within $\delta$ of its target. A deviation restricted to this history
is a legal tail deviation, hence earns at most target plus $2\delta$.
This holds even for histories made likely by the deviator. Replacing
the first $d\le D$ rewards by the tail average changes the full average
by at most $2MD/n$. Apply the public recursion to the terminal targets.
At every node prescribed play and the best reply have the same terminal
value by the Nash choice and induction. Thus

$$
|g_{n,i}(\sigma)-v_i|\le\delta+2MD/n,\qquad
g_{n,i}(\tau_i,\sigma_{-i})-g_{n,i}(\sigma)
\le 3\delta+4MD/n.
$$

Take $\delta$ small and then $n$ large. The identical profiles work for
the discounted evaluations in the audit, replacing $D/n$ by
$1-(1-q)^D\le Dq$ for sufficiently small discount weight $q$.
$\square$

The result preserves the chosen continuation payoffs and prefix policy.
Applying closed-game existence again need not preserve either. It gives
no claim of sequential equilibrium inside the infinite tails. For the
finite-round analogue with persistent information, see
[one private bit](PERSISTENT_PRIVATE_BIT.md).
