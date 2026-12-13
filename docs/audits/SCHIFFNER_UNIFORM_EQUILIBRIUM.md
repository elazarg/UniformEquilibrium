# Review of Schiffner’s uniform equilibrium theorem

External proof audit, December 13, 2026. [Repository status](../STATUS.md)
tracks the declarations available under this project's own imports.

**Verdict.** The formal proof establishes existence for the general finite
game with perfect public monitoring. I checked the application to the exact
local proposition in Lean. The comparison at the end uses Schiffner's
library as an external dependency. A normal build of this repository does
not include that library.

## What the theorem says

Yannik Ole Schiffner's [December 12 supplement](https://doi.org/10.5281/zenodo.25130585)
to [*Uniform equilibrium in finite stochastic games*](https://ssrn.com/abstract=7816902)
contains an unconditional theorem about simultaneous moves with perfectly
observed states and actions. The review concerns the archived formal proof.
The SSRN manuscript was inaccessible, and the [author's guide](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/tree/878e6e48907f1b212a71941d79bf5ababb417b1e)
says the formal and written arguments differ in places.

For a finite game let $v_i(s)$ be the proposed payoff for player $i$ starting
at state $s$. The theorem fixes the entire table $v$ before choosing the
accuracy. For each $\varepsilon>0$ it supplies one behavioral profile, one positive integer $N$
and one $q_0\in(0,1)$. From every initial state, for every $n\ge N$, it gives

$$
|g_{n,i}(s,\sigma)-v_i(s)|\le\varepsilon,\qquad
g_{n,i}(s,(\tau_i,\sigma_{-i}))\le g_{n,i}(s,\sigma)+\varepsilon.
$$

Every player and every replacement strategy are covered. The same bounds
hold with the same profile and target for normalized discounted rewards with
weights $q(1-q)^k$, starting at $k=0$, whenever $0<q\le q_0$. This allows a
different profile at each accuracy. It makes no promise of exact Nash
equilibrium, bounded memory or optimality after every history.

There are two useful entry points in the archive.

* `Paper.Statement` and `Paper.uniform` in `uniform-equilibrium/Statement.lean`
  give the finite-table formulation for rewards bounded in absolute value
  by one. The statement defines strategies, expectations, deviations and both
  evaluations directly. The proof translates them to the library.
* `UE.Game.uniform_equilibrium` in `lean/UniformEquilibrium/Existence.lean`
  accepts an arbitrary common reward bound. This is the most convenient
  theorem for applying the result here. The comparison below uses the sum
  of the absolute entries of the stage reward table as a bound. This works
  even if the reward table is identically zero.

## Does this settle the conjecture formulated here?

The relevant local proposition is [`uniformDeviationCapConstructorConjecture`](../../UniformEquilibrium/Conjecture/UniformExistenceConjecture.lean).
There are three possible sources of mismatch.

1. **Actions and information.** Specialize Schiffner's $A(s,i)$ to the
   project's $A(i)$. No dummy actions are introduced. A history in
   [the local model](../../UniformEquilibrium/ProofView/Concepts/Stochastic/Core/Basic.lean)
   consists of a chronological vector of completed state-action pairs and
   the current state. Schiffner uses the same pairs in reverse order and
   passes the current state separately. Both strategies choose a distribution
   at every such history, including unreachable histories. Independent draws
   have the product law. No public draw is supplied.
2. **Deviations.** Transport a prescribed plan from lists to vectors and
   any local deviation in the other direction. Appending a stage becomes
   prepending one list entry. Converting a vector to a list and back
   recovers its length and contents. Hence applying a local deviation to
   the transported plan gives exactly the transport of the deviated plan.
   This checks the direction needed for *all* local deviations.
3. **Payoff evaluation.** Run the local history process for $t$ stages and
   use Schiffner's recursion from that history to evaluate the reward $k$
   stages ahead. The expectation is the local expected reward at $t+k$.
   Induction on $k$ uses the product action law, then the same transition
   law, then the extended history. At $t=0$, summing over $k<n$ gives
   equality of the expected averages for every profile. The
   [local equivalence](../../UniformEquilibrium/ProofView/Concepts/Stochastic/Equilibrium/Uniform.lean)
   `hasUniformDeviationCapConstructor_iff` converts the two bounds above to
   the project's delivery and deviation caps.

## How the formal proof works

Names below refer to files under `lean/UniformEquilibrium/` in the archive.
These are the points where an apparently similar argument could lose
uniformity or assume extra structure.

### A fixed target from long-horizon bounds

In `Reduction.lean`, `Anchor` requires that prescribed play earn at least
$u_i-e$ and every unilateral deviation earn at most $u_i+e$, uniformly in
all sufficiently long horizons. Playing as prescribed is an admissible
deviation, so the second bound also gives the missing upper bound on
prescribed play. In `Statewise` the vector $u$ may still depend on $e$.
The proof of `fixed_target` takes a convergent subsequence of bounded vectors.
For each requested accuracy one sufficiently late member supplies **one
profile for the entire tail**. No convergence of the strategies is used.
`OnePlan.lean` combines the choices using the observed start state.
`Abel.lean` controls the finite prefix uniformly over bounded reward streams
when passing to discounts.

### Why a small probability can control deviations

`VariationPunishment.lean` supplies both sides of the individual minmax
guarantee. `Foundation.lean` chooses a fixed target at states already
satisfying `Statewise`. At every other state this choice has no equilibrium
hypothesis. In particular the proof never assumes existence at all
successor states.

A public test tree has a marked event of prescribed probability $p$.
A deviator could make that event much more likely. The crucial estimate in
`Detection.lean` controls the **joint** probability under deviation that
the event occurs and the test picks the wrong player. A single rule works
against every unilateral deviation, with bound $\sqrt{(|I|-1)p}$ for
nonempty $I$. Revealing the coordinates of a simultaneous draw in sequence
is used for the estimate. The actual plan still draws independently.
`Offer.anchor` in `Offer.lean` chooses this rule before taking the strategy,
so neither the strategy nor its horizon threshold depends on the deviation.
The resulting error is at most

$$
2e+(2B+6)\bigl(p+\sqrt{(|I|-1)p}\bigr),
$$

where $B$ bounds absolute stage rewards. Without the identification
estimate, an argument based only on small $p$ would fail.

### What replaces absorption in a game that can return

`Cost.lean` prices a promised payoff by the error and marked-event
probability needed to deliver it. The cost has a positive lower bound on
unresolved states for small tolerances, since otherwise the preceding
estimate would solve such a state. The one-stage rule in
`CostRecursion.lean` allows the next promise $W$ to depend on both the
joint move and the next state. Supported moves give the player the same
conditional expected promise $Y_i$. Omitted moves are tested against
punishment values with slack.

Smoothing and a quadratic correction give the key inequality in
`Potential.lean`. Write $L$ for the unresolved states and $t$ for the
successor. For feasible data and some $c>0$,

$$
V_s(Y)+c\,\mathbb E[\mathbf 1_{t\notin L}+\|W-Y\|_2^2]
\;\le\;\mathbb E[\mathbf 1_{t\in L} V_t(W)].
$$

Thus both reaching a solved state and changing the promised payoff have
a cost. The hard case is a class of states where play can keep returning
with a common promise. In this case the inequality alone permits equality.
The proof has to examine the stage rewards actually earned during such play.
`OccupationSafe.lean` implements invariant frequencies under explicit
incentive and connectivity conditions. In particular a stationary
distribution by itself would be insufficient.

### Why simultaneous critical levels matter

`Landscape.lean` makes a common small linear perturbation. The genericity
theorem in `Morse.lean` permits critical levels to coincide across states
when the corresponding payoff points coincide. In `Allocation.lean` the
index assigned to a component is the Brouwer degree of the one-stage
equilibria with outputs in that component. A choice of successor components
affects the inputs to the other states, so choosing a positive-index
component at each state independently would leave a gap.

One illuminating restriction comes from `Region.freeze` in
`NoLottery.lean`. In the communicating region of that lemma, a small
perturbation of promises along a negative-curvature direction lowers the
potential on either side. If the perturbation has conditional mean zero
for the relevant supported actions, it preserves the incentive equations.
The potential inequality then forces the perturbation to vanish on every
positive-probability outcome. Applying this first to a centered transition
indicator and then to a product of two centered action indicators proves
the two restrictions in `Determinism.lean`. At such a saddle the successor
is deterministic conditional on a supported joint move, and at most one
player genuinely mixes. Both conclusions are local.

`IndexSaddle.lean` and `IndexSaddleCount.lean` turn the relevant local
indices into counts of action rectangles. `Switching.lean` supplies the
finite simultaneous choice argument. At a critical level the proof must
control two kinds of obstruction together. `NestedIncomingDescent.lean`
uses a common collection of rectangles for both, so the overlap test
also covers a pair drawn from different kinds. The hypotheses needed for
this descent are supplied in `Existence.lean`.

The final contradiction in `Descent.solved` in `AllocationGlobal.lean` is
finite. Start above all the boxes with index one. Among the starting
level and the finitely many critical heights, choose the lowest successful
positive level. If a state is unresolved, minimizing over its chosen
component produces a strictly lower positive critical height. The descent
argument crosses to the greatest such height below the chosen level,
contradicting minimality.

## Reproduction record

This comparison uses UniformEquilibrium revision
[`02370708`](https://github.com/elazarg/UniformEquilibrium/commit/02370708f71887ec715acb0a22f43a4dbecad8e5)
and the shared Mathlib revision
[`fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The input is `uniform-equilibrium-supplement.zip` from
[Zenodo record 25130585](https://zenodo.org/records/25130585).
Its SHA-256 is
`715d6ab4b9c121d1c45a98afaed7c15f867845a476beb232eff0a505eb604e26`.

The archive specifies Lean 4.37.0-rc2. This audit uses Lean 4.36.0.
I compared the topology declarations across the two Mathlib releases.
Their types agree. The table gives the complete source substitutions.

| Archived Mathlib name | Local name | Occurrences |
| --- | --- | ---: |
| `continuous_subtypeVal` | `continuous_subtype_val` | 18 |
| `nhdsWithin_eq_map_subtypeVal` | `nhdsWithin_eq_map_subtype_coe` | 4 |
| `map_nhds_subtypeVal` | `map_nhds_subtype_val` | 1 |

To reproduce the check, apply those replacements to the extracted Lean
sources under `lean/UniformEquilibrium/`. Use the order in the table.
The only files that change are `Allocation`, `AllocationPieces`,
`IndexRectangle`, `IndexSaddleLocal`, `NestedChange`, `NestedMotion`,
`NestedMoveLabels`, `NestedNearby` and `NestedTransfer`. Compare the
result against the zip member by member, preserving line endings.

1. In an empty output directory build the transitive local imports of
   `uniform-equilibrium/Statement.lean` in dependency order. Use
   `LEAN_NUM_THREADS=1`, the 4.36 toolchain and
   `lean -j1 -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -o <object> <source>`.
   Use the module path relative to `lean/` for each object, with
   `Statement.olean` at the output root. Put only this output directory
   and the libraries for Mathlib and its dependencies on `LEAN_PATH`.
   The 247 files comprise 241 game modules, their umbrella, four modules
   from the quitting library and the independent statement. In particular
   the imports from the quitting library are `Basic`, `Brouwer.Core`,
   `Brouwer.Approx` and `Brouwer.Deg`. The quitting existence theorem
   plays no role.
2. After this build, expose the local project's compiled `Conjecture`
   and `ProofView` subdirectories under the external output's
   `UniformEquilibrium/` directory using symlinks. Append the project's
   `lake env printenv LEAN_PATH` to the search path, leaving the external
   output first. This handles the shared top-level module name.
   Compile the listing below as `SchiffnerReview.lean` with `lean -j1`.
3. Import `Statement` and `SchiffnerReview` together in `Audit.lean`.
   Print the axioms of the four theorems below and compile to
   `Audit.olean`. Export their transitive dependencies with
   `leanexport Audit -- UE.main UE.Game.uniform_equilibrium Paper.uniform SchiffnerReview.verified`.
   Check the export in Nanoda with unpermitted axioms set to hard errors.
   The permitted list is `propext`, `Classical.choice` and `Quot.sound`.

### Outcome

Lean checked all 247 files after the name substitutions. A byte comparison
against the archive confirmed that reversing the listed changes recovers
the sources. The external build emitted 20 warnings about syntax,
deprecations and unused arguments or variables. There were no remaining
errors. The comparison compiled without warnings.

| Theorem | What the check establishes |
| --- | --- |
| `UE.main` in `Existence.lean` | The library's target for nonempty finite player and state types |
| `UE.Game.uniform_equilibrium` in `Existence.lean` | The explicit bounds for all starts, including arbitrary nonempty finite menus |
| `Paper.uniform` in `Statement.lean` | The independent normalized finite-table specification |
| `SchiffnerReview.verified` below | The local proposition with its original hypotheses and quantifiers |

Lean's `#print axioms` returned exactly the three permitted axioms for each.
The local comparison is a standalone application of an external theorem.
It adds no import to the project's libraries and has no entry in the
project's production axiom audit.

Nanoda independently checked 67,101 declarations in the joint
export of the four theorems and their dependencies with no errors.
The export comprised 564,958,172 bytes. Its SHA-256 in this run was
`c2e632a0193f666d13407409ed66ee16b99077d76bdf6f413dc9107e9e284e0a`.

<details>
<summary>Standalone Lean comparison, SchiffnerReview.lean</summary>

The file below is the complete comparison checked with the external
objects on the search path. It has SHA-256
`1dc9edda1c345927ea9997230f79ef837a5cf32731f043cfa68e34cef1322576`.

```lean
import UniformEquilibrium.Conjecture.UniformExistenceConjecture
import UniformEquilibrium.ProofView.Concepts.Stochastic.Equilibrium.Discounted
import UniformEquilibrium.Existence

/-!
Independent comparison of Yannik Ole Schiffner's December 12, 2026 supplement
(doi:10.5281/zenodo.25130585) with UniformEquilibrium's conjecture.
This standalone audit requires both libraries on the search path.
-/
noncomputable section
namespace SchiffnerReview
open GameTheory Math.Probability Math.PMFProduct

variable {T : Type} [Fintype T]

def law (p : PMF T) : UE.Law T :=
  ⟨fun t => (p t).toReal, fun _ => ENNReal.toReal_nonneg, pmf_toReal_sum_one p⟩

def pmf (p : UE.Law T) : PMF T :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p.mass a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.pos a), p.total, ENNReal.ofReal_one])

theorem pmf_law (p : PMF T) : pmf (law p) = p := by
  ext t
  exact ENNReal.ofReal_toReal (p.apply_ne_top t)

variable {I : Type} (G : StochasticGame I)
abbrev acts (_ : G.State) := G.Act

def past : {n : ℕ} → G.StageRecord n → UE.History (acts G)
  | 0, _ => []
  | n+1, r =>
    ⟨(r (Fin.last n)).1, (r (Fin.last n)).2⟩ :: past (Fin.init r)

def record : UE.History (acts G) → Σ n, G.StageRecord n
  | [] => ⟨0, Fin.elim0⟩
  | ⟨s, a⟩ :: h => ⟨(record h).1 + 1, Fin.snoc (record h).2 (s, a)⟩

theorem record_past {n : ℕ} (r : G.StageRecord n) :
    record G (past G r) = ⟨n, r⟩ := by
  induction n with
  | zero =>
    have e : r = (Fin.elim0 : G.StageRecord 0) := funext fun i => Fin.elim0 i
    subst r
    rfl
  | succ n ih =>
    rw [past, record, ih]
    exact congrArg (Sigma.mk (β := G.StageRecord) (n + 1)) (Fin.snoc_init_self r)

theorem past_snoc {n : ℕ} (r : G.StageRecord n) (s : G.State) (a : G.JointAct) :
    past G (n := n + 1) (Fin.snoc r (s, a)) = ⟨s, a⟩ :: past G r := by
  rw [past, Fin.snoc_last, Fin.init_snoc]

section
variable [∀ i, Fintype (G.Act i)]

def readPlan (σ : UE.Profile (acts G)) : G.BehaviorProfile :=
  fun i _ h => pmf (σ i (past G h.1) h.2)

def writeDev (i : I) (τ : G.BehaviorStrategy i) : UE.Strategy (acts G) i :=
  fun h s => law (τ (record G h).1 ((record G h).2, s))

theorem update [DecidableEq I] (σ : UE.Profile (acts G)) (i : I) (τ : G.BehaviorStrategy i) :
    readPlan G (Function.update σ i (writeDev G i τ)) =
      Function.update (readPlan G σ) i τ := by
  funext j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    funext n h
    simp only [readPlan, Function.update_self, writeDev, pmf_law]
    rw [record_past G h.1]
  · rw [Function.update_of_ne e]
    funext n h
    simp only [readPlan, Function.update_of_ne e]

variable [Fintype I] [DecidableEq I] [Fintype G.State]

def game : UE.Game (acts G) where
  move s a := law (G.transition s a)
  reward := G.stagePayoff
  B := ∑ s, ∑ a : G.JointAct, ∑ i, |G.stagePayoff s a i|
  nonneg := by positivity
  bounded s a i := by
    apply le_trans _ (Finset.single_le_sum (f := fun u =>
      ∑ b : G.JointAct, ∑ j, |G.stagePayoff u b j|) (fun _ _ => by positivity)
      (Finset.mem_univ s))
    apply le_trans _ (Finset.single_le_sum (f := fun b : G.JointAct =>
      ∑ j, |G.stagePayoff s b j|) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun j => |G.stagePayoff s a j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

variable (σ : UE.Profile (acts G)) (s : G.State) (i : I)

omit [Fintype G.State] in
theorem joint {t : ℕ} (h : G.Hist t) (f : G.JointAct → ℝ) :
    (UE.productLaw σ (past G h.1) h.2).mean f =
      expect (G.stageActionDist (readPlan G σ) h) f := by
  rw [expect_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [UE.productLaw, StochasticGame.stageActionDist, pmfPi_apply,
    ENNReal.toReal_prod, readPlan, pmf, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (UE.Law.pos _ _)]

/-- Evaluate a fixed future stage by first running the repository's history process
for t steps, then Schiffner's recursion for the remaining k steps. -/
theorem tower (k t : ℕ) :
    expect (G.histDist (readPlan G σ) s t)
      (fun h => (game G).stage σ i k (past G h.1) h.2) =
      G.expectedStagePayoff (readPlan G σ) s (t+k) i := by
  induction k generalizing t with
  | zero =>
    simp only [UE.Game.stage, joint, StochasticGame.expectedStagePayoff,
      StochasticGame.stageEUAt, Nat.add_zero]
    rfl
  | succ k ih =>
    rw [show t + (k + 1) = t + 1 + k by omega, ← ih (t + 1)]
    rw [G.histDist_succ, expect_bind]
    apply congrArg (expect _)
    funext h
    rw [UE.Game.stage, joint, expect_bind]
    apply congrArg (expect _)
    funext a
    rw [expect_bind, expect_eq_sum]
    simp only [expect_pure, past_snoc]
    rfl

theorem average (n : ℕ) :
    G.finiteAveragePayoff s n (readPlan G σ) i =
      UE.avg ((game G).stream s σ i) n := by
  rw [G.finiteAveragePayoff_eq_sum_expectedStagePayoff, UE.avg, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have a := tower G σ s i t 0
  rw [Nat.zero_add, G.histDist_zero, expect_pure] at a
  exact a.symm

end

/-- No hypothesis beyond those in the local conjecture. -/
theorem verified [Fintype I] [DecidableEq I] [Finite G.State] [∀ i, Finite (G.Act i)]
    [∀ i, Nonempty (G.Act i)] (s : G.State) :
    G.uniformDeviationCapConstructorConjecture s := by
  let states := Fintype.ofFinite G.State
  let actions (i : I) := Fintype.ofFinite (G.Act i)
  obtain ⟨v, _, h⟩ := (game G).uniform_equilibrium (game G).bounded
  refine ⟨v s, (G.hasUniformDeviationCapConstructor_iff s _).mpr ?_⟩
  intro ε he
  obtain ⟨σ, N, _, _, _, _, ok⟩ := h ε he
  refine ⟨readPlan G σ, N, fun n hn => ⟨?_, ?_⟩⟩
  · intro i τ
    rw [← update G σ i τ, average, average]
    exact ((ok s).1 n hn i).2 (writeDev G i τ)
  · intro i
    rw [average]
    exact ((ok s).1 n hn i).1

#print axioms verified
end SchiffnerReview
```

</details>
