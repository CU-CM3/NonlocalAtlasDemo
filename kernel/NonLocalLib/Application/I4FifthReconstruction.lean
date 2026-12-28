module

public import NonLocalLib.Application.I3FifthObservation
public import NonLocalLib.Application.I4
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Exact-data regularization on an exterior observation set

Ghosh, Rüland, Salo and Uhlmann (2020), Theorem 2 and Section 2.1.
The trial space is the closure of the smooth interior tests. The
support condition and membership in that closure are kept separate.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

local instance problemReal (s : ℝ) (U : Set X) : InnerProductSpace ℝ (space s U) :=
  InnerProductSpace.rclikeToReal ℂ _

def objective (s : ℝ) (U W : Set X) (v : Data X) (a : ℝ) (w : space s U) : ℝ :=
  ‖observe s W w - observe s W v‖ ^ 2 + a * ‖w‖ ^ 2

theorem unique_minimum (s : ℝ) (U W : Set X) (v : Data X) {a : ℝ} (ha : 0 < a) :
    ∃! w, IsMinOn (objective s U W v a) Set.univ w := by
  change ∃! w, IsMinOn (cost (fromTrial s U W) (observe s W v) a) Set.univ w
  simpa only [Set.mem_univ,true_and] using existsUnique_minimum
    (fromTrial s U W) (observe s W v) a Set.univ_nonempty isClosed_univ convex_univ ha

theorem exact_limit [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen W) (hne : W.Nonempty) (hd : Disjoint U W) (v : Data X)
    (w : ℝ → space s U) (hw : ∀ a > 0, IsMinOn (objective s U W v a) Set.univ (w a)) :
    Tendsto (fun a => (w a : Data X)) (𝓝[>] 0) (𝓝 v) ↔ v ∈ space s U := by
  constructor
  · intro ht
    have hc : IsClosed (space s U : Set (Data X)) := Submodule.isClosed_topologicalClosure _
    exact hc.mem_of_tendsto ht (Eventually.of_forall fun a => (w a).property)
  · intro h
    let z : space s U := ⟨v,h⟩
    have hh := (regularization (fromTrial s U W) (injective hs hs' ho hne hd) z).2.2 w hw
    exact tendsto_subtype_rng.mp hh

-- claim: I4-t2@1
/-- For the actual restricted fractional Laplacian, exterior data distinguish
any two fields vanishing there. Each penalized problem has a unique minimizer.
Strong convergence in the full Hˢ norm holds exactly for targets in the
closure of the interior tests. The exterior open set must be nonempty. -/
theorem reconstruction [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen W) (hne : W.Nonempty) (hd : Disjoint U W)
    (v : Data X) (hv : Off (realize s v) W) :
    (∀ u : Data X, Off (realize s u) W → observe s W u = observe s W v → u = v) ∧
    (∀ a > 0, ∃! w, IsMinOn (objective s U W v a) Set.univ w) ∧
    (∀ w : ℝ → space s U, (∀ a > 0, IsMinOn (objective s U W v a) Set.univ (w a)) →
      (Tendsto (fun a => (w a : Data X)) (𝓝[>] 0) (𝓝 v) ↔ v ∈ space s U)) :=
  ⟨fun _ hu he => distinguish hs hs' ho hne hu hv he, fun _ ha => unique_minimum s U W v ha,
    exact_limit hs hs' ho hne hd v⟩

#print axioms reconstruction

end NonLocalLib.Application.I4.Exterior
