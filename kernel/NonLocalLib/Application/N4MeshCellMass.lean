module

public import NonLocalLib.Application.N4MeshGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faces are null and disjoint cell interiors use at most the domain volume
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

namespace Grid

variable (M : Grid Ω R h)


theorem in_cells (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ Ω → ∃ K ∈ M.cells, x ∈ interior K := by
  have h : ∀ᵐ x ∂μ, ∀ K ∈ M.cells, x ∉ frontier K := by
    apply (ae_ball_iff M.cells.countable_toSet).mpr
    intro K hK
    rw [ae_iff]
    simpa using (M.convex K hK).addHaar_frontier μ
  filter_upwards [h] with x hx
  intro ho
  obtain ⟨K,hK,hin⟩ := M.cover _ ho
  exact ⟨K,hK,of_not_not (fun he => hx K hK ⟨subset_closure hin,he⟩)⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem finite (hΩ : μ Ω ≠ ⊤) (hK : K ∈ M.cells) : μ (interior K) ≠ ⊤ :=
  measure_ne_top_of_subset (M.inside _ hK) hΩ

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem total (hΩ : μ Ω ≠ ⊤) :
    ∑ K ∈ M.cells, μ.real (interior K) ≤ μ.real Ω := by
  rw [← measureReal_biUnion_finset M.disjoint
    (fun _ _ => isOpen_interior.measurableSet) (fun _ hK => M.finite hΩ hK)]
  exact measureReal_mono M.inside_all hΩ

end Grid

end NonLocalLib.Application.N4.Conforming
