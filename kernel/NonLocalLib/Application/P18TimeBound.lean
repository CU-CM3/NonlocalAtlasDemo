module
public import NonLocalLib.Application.P18Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Preserve the separate bound at every time under uniform convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.Trajectory
variable {U : Set (Body 2)} {T : ℝ} {φ : ℕ → ℕ}
    {u : ℕ → ℝ → SliceField U ℝ} {x : ℝ → SliceField U ℝ}

theorem fixed_time_bounds
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M)
    (hx : TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ y ∂volume.restrict U, ‖x t y‖ ≤ M := by
  intro t ht
  obtain ⟨M,hM,h⟩ := hbound t ht
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hx.tendsto_at ht)
  obtain ⟨ψ,_,hh⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (μ := volume.restrict U) (f := fun n => ⇑(u (φ n) t)) (g := ⇑(x t))
    (by norm_num : (2:ℝ≥0∞) ≠ 0) hv).exists_seq_tendsto_ae
  refine ⟨M,hM,?_⟩
  filter_upwards [hh,ae_all_iff.mpr h] with y hy hm
  exact le_of_tendsto hy.norm (.of_forall fun n => hm (φ (ψ n)))

#print axioms fixed_time_bounds

end NonLocalLib.Application.P18.ScalarSections
