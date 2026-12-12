# E3 has a stable four-phase equilibrium

Astra Program Review. Ordinary proof and exact rational certificate.
This supplies an independent behavioral equilibrium on the E3 search
table, robust to simultaneous perturbations of all 60 rewards. No Lean
checks or general Fin4 solution are claimed.

## The benchmark

For players 0 through 3, encode the first nonempty quitting coalition
by the sum of its powers of two. The original rewards in mask order are

```
 1    (1,5,0,0)          2    (4,1,0,0)
 3    (1,1,1,1)          4    (0,0,1,4)
 5    (1,-5/2,1,2)       6    (0,1,1,1)
 7    (8,-4,0,0)         8    (0,0,4,1)
 9    (1,0,1,1)         10    (2,1,16,1)
11    (0,7,0,0)         12    (1,1,1,1)
13    (0,0,0,4)         14    (0,0,17,0)
15    (-1,-1,-1,-1)
```

This is (7.262) in the [Snell notebook](CODEX_SNELL__AGGREGATE_PAID_ORIENTATION_FINITE_ATOM_AND_NORMALIZED_PASSPORT.md).
The [E3 search record](CODEX_NEGATIVE_CERTIFICATE__ASYMMETRIC_STATIONARY_SEAM_CLOSURE.md#the-e3-singleton-deformation)
reports exact stationary and period-two exclusions, excludes sure
hazards in period three, and leaves a proper period-three search open.
It also identifies the failure of a particular soft-response branch
and reports small positive errors for supplied profiles. I did not
reaudit the exclusions. The proof here needs none of them. I found no
prior E3-specific payoff solution in those records or by matching the
listed rows, but did not eliminate possible coverage by other theorems.
There is no assertion that four is the shortest period.

## Claim and certificate

With live and Never reward zero, E3 has an exact terminal Nash profile.
The same profile serves every sufficiently long expected-average
horizon at each positive accuracy. Its fixed target has sup distance
less than $2\cdot10^{-9}$ from

$$
 (1.721052818,\ 0.972442567,\ 3.017862540,\ 0.957658916).
$$

Every table at sup distance at most $10^{-7}$ from E3 has the same
conclusion with its own profile and target. Each profile repeats four
independent product rows with support masks 14,13,7,15 in play order.
The following rational centers for the hazards have denominator
$10^{16}$, with exact zero entries retained.

```
               0 4401973263933020  961865992576691 2864997153922470
5012297143562820                0 2549658644796770 2045575357707460
1422605956592910 1756275483808200 4159583931489510                0
 958439550570149 6869246645592580 2880548013345690  415993759179618
```

The profile is specified by a unique local root, not by rounding these
centers. A numerical Newton search over assumed active supports produced
the seed. The following independent rational check includes all data.

```sh
python3 math/experiments/ASTRA_PROGRAM_REVIEW__E3_FOUR_PHASE_CERTIFICATE.py
```

The [checker](../experiments/ASTRA_PROGRAM_REVIEW__E3_FOUR_PHASE_CERTIFICATE.py)
uses Python fractions only. To obtain the 16 continuation-value
centers, compute each phase's one-tour unconditioned first-exit
numerator at these hazards and divide by one minus the product of
all 16 Continue probabilities. Round to the nearest multiple of
$10^{-16}$. These values are before the phase's actions.

Write $Q_{ti}$ and $C_{ti}$ for the forced Quit and Continue offers
against the three rival hazards, using $v_{t+1,i}$ on all Continue
and taking the phase index modulo four. For the 29 unknowns x (the
13 active hazards and 16 values), form the polynomial vector F with

$$
 v_{ti}-C_{ti}\quad\text{for all }t,i,\qquad
 v_{ti}-Q_{ti}\quad\text{on active positions}.
$$

At center z let $J=DF(z)$ on E3. The checker computes derivatives by
unit forward differences, exact by separate affinity. It uses rational
Gauss–Jordan elimination and verifies in induced sup norm

$$
 \|J^{-1}\|<35,\qquad \|F(z)\|_\infty<69/10^{16}.
$$

The omitted Quit inequalities have margins $v_{ti}-Q_{ti}$ respectively
at least $0.6632,0.5934,0.6177$ at z for players 0,1,3 in the first
three phases.

For the original table use $a=10^{-9}$ and perturbation bound $p=0$.
For the entire nearby box use $a=10^{-5}$ and $p=10^{-7}$.
Throughout the radius-a sup box around z all active probabilities lie
strictly between 0.04 and 0.70 and all values have magnitude below 18.
Any endpoint has at most four input variables, three hazards and possibly
a continuation. A mixed second derivative of two hazards is a signed
four-term difference of conditional payoffs bounded in magnitude by
$4\cdot18=72$. A mixed derivative with the continuation has magnitude
at most one, and all diagonal second derivatives vanish. Thus the
variation of the whole derivative matrix in induced sup norm is at
most $4^2\cdot72 a=1152a$. Perturbing the reward table additionally
changes each endpoint by at most p at the center and its hazard
derivatives by at most $2p$ each. Write $F_r$ for the perturbed system.

The map $x\mapsto x-J^{-1}F_r(x)$ moves the center by at most
$35(69/10^{16}+p)<a/2$ and has Lipschitz constant at most
$35(1152a+6p)<1/2$ throughout the closed box. Hence it has a unique
fixed point there. The quiet margins decrease by at most
$(1+3\cdot36)a+p$, leaving all above 0.59. The first-phase value at
this root gives the target, with the displayed rounding tolerance
following from the smaller box.

## All deviations and long horizons

For each owner i the checker bounds

$$
 \prod_{t=0}^3\prod_{j\ne i}(1-q_{tj})<1/10
$$

even at the lowest allowed active hazards in the larger box. The
Bellman equalities give prescribed payoff $v_{ti}$ by iteration and
vanishing survival. Both pure actions are capped by that value at
each live phase. Iterating the inequality against an arbitrary
behavioral replacement leaves a continuation term bounded by
$18\cdot10^{-k}$ after k periods. Thus even a player who always
waits cannot improve. For horizon T the expected difference between
terminal and average payoff is uniformly at most
$18\cdot4/(T(1-1/10))$ since the number of initial live stages is
bounded in expectation by the geometric sum. Twice this error controls
unilateral gains. The target and profile are fixed before accuracy.

## What the example tests

The reported soft-response branch with total hazard tending to zero
has strictly positive limiting Continue advantages $22/73$.
Consequently even its actual sum of one-row maximum regrets divided
by total absorption charge has liminf at least $22/(4\cdot73)$:
each row pays at least its largest hazard times the least advantage,
and total hazards dominate absorption charge. The new four-phase
cycle has ratio exactly zero at positive charge. A selector of just
one fixed-point branch would therefore have missed a solution on the
very same table. The Newton seed came from a search of periodic
equations, without running an exhaustive value grid.

## A different equilibrium tolerates four independently unbounded grand receipts

Keep the 56 original entries on proper coalitions fixed initially.
Each of the four grand-coalition receipts can be chosen independently
anywhere in the following half-lines, in player order:
$$
 r_0(15)\le28,\quad r_1(15)\le31,\quad
 r_2(15)\le88,\quad r_3(15)\le89.
$$
These are mask numbers. This includes the original E3 grand vector.
One common exact periodic terminal Nash profile and one common target
work for the whole family. Thresholds for convergence may depend on
the chosen finite rewards.

Use masks 11,13,7,14, in chronological order. Each date leaves exactly
one player quiet. The
[second certificate](../experiments/ASTRA_PROGRAM_REVIEW__E3_TRIPLES_CERTIFICATE.py)
uses the rational helpers from the preceding certificate and the same
construction of the center. Run

```sh
python3 -B math/experiments/ASTRA_PROGRAM_REVIEW__E3_TRIPLES_CERTIFICATE.py
```

At the displayed grand upper corner the 12 hazards and 16 values use
the same denominator $10^{16}$ and box radius $10^{-9}$. The checker
gives inverse norm less than 24 and residual less than $10/10^{16}$.
All active hazards are in $(0.03,0.6)$ and the rival survival per
period is less than $1/5$ for each player. The four quiet margins
in phase order are at least $(731,299,476,133)/10^5$ at the center,
corresponding to players 2,1,3,0. Replacing 18 by 90 in the derivative
proof gives matrix variation at most $5760\cdot10^{-9}$, and each
quiet comparison changes by at most $541\cdot10^{-9}$. Thus the
same contraction proof gives a true root with all quiet margins
greater than $1/1000$. Its first-phase payoff lies within $2\cdot
10^{-9}$ in sup norm of
$(0.950398957,1.333398227,2.262369312,0.980394690)$.

A grand exit cannot occur under prescription or under a unilateral
action at an active position. The grand reward appears only in
the omitted player's Quit offer on that player's quiet date, with
strictly positive coefficient equal to the product of all three
active hazards there. Decreasing any or all grand entries preserves
the full system with the same root and weakly improves these guards.
The previous stopping-time and horizon proof applies with each new
table's finite reward bound.

There is also a direct linear enlargement at this fixed exact root.
For each recipient allow any change to the fourteen proper remaining
nonempty mask entries (that is, all masks 1 through 14) annihilating
the four linear changes to that recipient's passive exit numerators
and the four linear changes to their Quit offers, holding hazards
fixed. These are at most eight homogeneous constraints per row,
so their joint space has dimension at least 24. They leave the
values, absorption probabilities and all comparisons unchanged.
The four one-sided grand choices remain independent of this space.
No claim of individually unrestricted coordinate changes inside
that linear space is intended.
