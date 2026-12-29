module
public import NonLocalLib.Application.P19PlanarJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The deformation measure of a flat cut
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {n : E} {φ : E → ℝ}

theorem across (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    -(∫ x, (positiveSide n).indicator (slopeAt φ e) x) = ⟪n,e⟫ * ∫ x, φ x ∂area n 0 := by
  rw [split_integral he ((test_integrable hφ hc e).indicator (positive_measurable n))]
  simp_rw [step_derivative he hφ hc n]
  rw [integral_const_mul]
  rcases lt_trichotomy 0 ⟪n,e⟫ with hp|hp|hp
  · rw [ite_eq_left hp,projected_integral hn he hp.ne' 0 hφ.continuous.measurable,abs_of_pos hp]
    ring
  · simp [← hp]
  rw [ite_eq_right hp.not_gt,ite_eq_left hp,projected_integral hn he hp.ne 0 hφ.continuous.measurable,
    abs_of_neg hp]
  ring

theorem flat_weak (v : E) (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hD : MeasurableSet D) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) :
    -(∫ x in D, ⟪cut n v x,e⟫ * fderiv ℝ φ x e) =
      ∫ x in disk D n, ⟪v,e⟫ * ⟪n,e⟫ * φ x ∂surface k E := by
  have hu (x : E) (hx : x ∉ D) : ⟪cut n v x,e⟫ * fderiv ℝ φ x e = 0 := by
    have hh : fderiv ℝ φ x = 0 := not_not.mp fun h => hx (hs (support_fderiv_subset ℝ h))
    simp [hh]
  have hz (x : E) (hx : x ∉ D) : φ x = 0 :=
    not_not.mp fun h => hx (hs (subset_closure (show x ∈ Function.support φ from h)))
  have hx (x : E) : ⟪cut n v x,e⟫ * fderiv ℝ φ x e =
      ⟪v,e⟫ * (positiveSide n).indicator (slopeAt φ e) x := by
    by_cases h : x ∈ positiveSide n <;> simp [cut,h,slopeAt]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hu,disk,← Measure.restrict_restrict hD,
    ← level_surface hd hn,integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp_rw [hx]
  rw [integral_const_mul,← mul_neg,across hn he hφ hc,mul_assoc]

#print axioms across
#print axioms flat_weak

end NonLocalLib.Application.P19.IntegralGeometry
