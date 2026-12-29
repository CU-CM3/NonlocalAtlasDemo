module
public import NonLocalLib.Kernel.ChordStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence at a chord length chosen from the actual data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

theorem chord_small [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
    (hi : Integrable (fun ξ => (radius ξ)⁻¹) μ)
    (hw : Measurable w) (hz : ∀ n, Measurable (z n)) (hd : ∀ n, 0 < δ n)
    (hu : ∀ n, Integrable (fun x => ‖z n x - w x‖))
    (ht : Tendsto (fun n => (∫ x, ‖z n x-w x‖) / δ n) atTop (𝓝 0)) :
    Small (μ.prod (volume.restrict U))
      (fun n y => chord P (δ n) (z n) y - chord P (δ n) w y) := by
  let ν := μ.prod (volume.restrict U)
  have hμ : ν ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hm (n : ℕ) : Measurable (fun y => chord P (δ n) (z n) y - chord P (δ n) w y) :=
    (chord_meas P (hz n) _).sub (chord_meas P hw _)
  refine ⟨fun n => (hm n).aestronglyMeasurable,?_⟩
  have h := ht.const_mul (2*(∫ ξ, (radius ξ)⁻¹ ∂μ))
  rw [mul_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun _ => clipped_nonneg _) (fun n => ?_) h
  obtain ⟨hi',he⟩ := error_budget hi (hu n) (δ n)
  refine le_trans ?_ he.le
  refine (integral_mono (clip_int (hm n).aestronglyMeasurable) (hi'.mono_measure hμ)
    (fun y => (min_le_right _ _).trans (chord_stable P (hd n) _ _ y))).trans ?_
  exact integral_mono_measure hμ (.of_forall fun y =>
    (abs_nonneg _).trans (chord_stable P (hd n) _ _ y)) hi'

#print axioms chord_small

end NonLocalLib.Kernel.BondPassage
