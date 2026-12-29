module
public import NonLocalLib.Application.P18JumpDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Localize both terms of the distributional derivative to the test ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {p : Body 2} {r t : ℝ} {φ : Body 2 → ℝ}

def gradientExt (s : Variation D J u) := D.indicator s.grad

theorem gradient_ext_int (s : Variation D J u) :
    Integrable (gradientExt s) volume := s.density.integrable_indicator s.domain.measurableSet

theorem jump_action (s : Variation D J u) (p : Body 2)
    (ht : tsupport φ ⊆ closedBall x r) (hm : ∀ z, |φ z| ≤ M) :
    |∫ z in J, s.amplitude z * ⟪s.normal z,p⟫ * φ z ∂surface 1 (Body 2)| ≤
    (jumpCharge s).real (closedBall x r) * M * ‖p‖ := by
  rw [← jump_integral,← integral_mul_const,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (((Integrable.norm s.finite).indicator measurableSet_closedBall).mul_const M |>.mul_const ‖p‖) ?_
  filter_upwards [s.cover.unit_ae] with z hz
  by_cases h : z ∈ closedBall x r
  · rw [indicator_of_mem h,norm_mul,norm_mul,Real.norm_eq_abs ⟪_,_⟫,Real.norm_eq_abs (φ z)]
    have hh := abs_real_inner_le_norm (s.normal z) p
    rw [hz,one_mul] at hh
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (hm z)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport (mt (@ht z) h)]
  simp

theorem bulk_action (s : Variation D J u) (p : Body 2) (hx : x ∈ D)
    (hd : closedBall x r ⊆ D)
    (ht : tsupport φ ⊆ closedBall x r) (hm : ∀ z, |φ z| ≤ M) :
    |∫ z in D, ⟪s.grad z - s.grad x,p⟫ * φ z| ≤
    (∫ z in closedBall x r, ‖gradientExt s z - gradientExt s x‖) * M * ‖p‖ := by
  let G := gradientExt s
  have he : (∫ z in D, ⟪s.grad z - s.grad x,p⟫ * φ z) =
      ∫ z in closedBall x r, ⟪s.grad z - s.grad x,p⟫ * φ z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hd (ht h))),mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r) (fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (mt (@ht z) hz),mul_zero])]
  rw [he,← integral_mul_const,← integral_mul_const,← Real.norm_eq_abs]
  have hf : IntegrableOn (fun y => ‖G y - G x‖) (closedBall x r) :=
    ((gradient_ext_int s).integrableOn.sub (integrableOn_const (C := G x) measure_closedBall_lt_top.ne)).norm
  apply norm_integral_le_of_norm_le ((Integrable.mul_const hf M).mul_const ‖p‖)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  simp only [G,gradientExt,indicator_of_mem hx,indicator_of_mem (hd hz)]
  rw [norm_mul,Real.norm_eq_abs ⟪_,_⟫,Real.norm_eq_abs (φ z)]
  exact (mul_le_mul (abs_real_inner_le_norm _ _) (hm z)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms gradient_ext_int
#print axioms jump_action
#print axioms bulk_action

end NonLocalLib.Application.P18.ScalarSections
