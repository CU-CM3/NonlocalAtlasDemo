module

public import NonLocalLib.Kernel.CrackModulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite samples control a family with a first-order squared translation bound -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


open Module

theorem scatter_from_shift {P : ℝ} (hr : 0 < R) (_hw : Field U w M)
    (h : ∀ z : Body d, ‖z‖ ≤ R → shift univ w z ≤ P*R) :
    scatter univ w R ≤ P*volume.real (ball (0:Body d) 1) * R^(finrank ℝ (Body d)+1) := by
  have he : scatter univ w R = ∫ z in closedBall (0:Body d) R, shift univ w z := by
    rw [← integral_indicator measurableSet_closedBall,scatter]
    simp [Set.indicator]
  rw [he]
  have hm (z : Body d) (hz : z ∈ closedBall (0:Body d) R) : ‖shift univ w z‖ ≤ P*R := by
    rw [Real.norm_eq_abs,abs_of_nonneg (shift_nonneg _ _ _)]
    apply h
    simpa using hz
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := shift univ w) measure_closedBall_lt_top hm
  rw [Measure.addHaar_real_closedBall volume _ hr.le] at hi
  exact (le_trans (le_abs_self _) hi).trans_eq (by rw [pow_succ]; ring)

theorem at_resolution {κ : ℝ} (reg : Regular univ U κ) (hr : R ∈ Ioc (0:ℝ) 1)
    {T : Set (Body d)} (centers : T ⊆ U) (cover : U ⊆ ⋃ y ∈ T, ball y (R / 2))
    {u v : Body d → ℝ} (hu : Field U u M) (hv : Field U v M)
    (sample : ∀ y ∈ T, |(∫ z in tests univ R y, u z) - ∫ z in tests univ R y, v z| ≤
      R * (κ * R ^ finrank ℝ (Body d))) {P : ℝ}
    (left : scatter univ u R ≤ P * R ^ (finrank ℝ (Body d) + 1))
    (right : scatter univ v R ≤ P * R ^ (finrank ℝ (Body d) + 1)) :
    dist hu.square.asLp hv.square.asLp ^ 2 ≤
      8*P/κ * R + 4*volume.real U * R^2 := by
  have pos := reg.pos
  have rp := hr.1
  rw [dist_sq]
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos rp (finrank ℝ (Body d))))
  apply (sample_global reg hr centers cover hu.square hv.square hu.outside hv.outside sample).trans
  apply le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add left right) (by norm_num : (0 : ℝ) ≤ 4)) _)
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

theorem Field.sample (hw : Field U w M) (r : ℝ) (x : Body d) :
    |∫ z in tests univ r x, w z| ≤ M * volume.real (tests univ r x) := by
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae (lt_top_iff_ne_top.mpr (tests_finite _ _ _))
  exact ae_restrict_of_ae (hw.bound.mono fun _ h => by simpa [Real.norm_eq_abs] using h)

#print axioms scatter_from_shift
#print axioms at_resolution
#print axioms Field.sample
end NonLocalLib.Kernel.FractureScale
