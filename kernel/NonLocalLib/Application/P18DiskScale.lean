module
public import NonLocalLib.Application.P18SquareLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Disk rescaling for a single end of a bond
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
open Module
open scoped Pointwise

theorem disk_scale (k : Radial) (F : Body 2 → ℝ) :
    (∫ z, F z ∂(Antiplane.bonds k).m) =
      ∫ ξ in ball (0:Body 2) 1, k.J ‖ξ‖/k.ε * F (k.ε • ξ) := by
  have he := k.radius
  let R := fun z : Body 2 => ((Antiplane.radial k).density (Body 2) z).toReal • F z
  have h := Measure.setIntegral_comp_smul_of_pos volume R (ball 0 1) he
  rw [smul_unitBall he.ne',Real.norm_of_nonneg he.le,smul_eq_mul] at h
  have h' : finrank ℝ (Body 2) = 2 := by simp [Body]
  rw [h'] at h
  change (∫ z, F z ∂(Antiplane.radial k).measure (Body 2)) = _
  rw [Radial.measure,integral_withDensity_eq_integral_toReal_smul
    ((Antiplane.radial k).measurable _) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ z in ball 0 k.ε, R z) = _
  apply mul_left_cancel₀ (show (k.ε^2)⁻¹ ≠ 0 by positivity)
  rw [← h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  have hn := (k.magnitude ‖ξ‖ ⟨norm_nonneg _,hξ.le⟩).1
  simp only [R,Radial.density,Antiplane.radial,norm_smul,Real.norm_of_nonneg he.le,
    mul_div_cancel_left₀ _ he.ne',smul_eq_mul,ENNReal.toReal_ofReal (by positivity :
      0 ≤ (k.ε^3)⁻¹*k.J ‖ξ‖)]
  field_simp

#print axioms disk_scale

end NonLocalLib.Application.P18.ScalarSections
