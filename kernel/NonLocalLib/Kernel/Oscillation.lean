module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compare averages on nested neighborhoods

Use probability measures so that no division by a zero volume occurs.
The small measure need not have the same center as the large one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Oscillation

open MeasureTheory Real Filter Set

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {u : X → ℝ}
    {p a b C K r β : ℝ}

def moment (u : X → ℝ) (p : ℝ) (μ : Measure X) :=
  ∫ x, |u x - ∫ y, u y ∂μ| ^ p ∂μ

theorem envelope [IsProbabilityMeasure μ] (hp : 0 ≤ p) (hu : Integrable u μ)
    (ha : ∀ᵐ x ∂μ, a ≤ u x) (hb : ∀ᵐ x ∂μ, u x ≤ b)
    (hi : Integrable (fun x => |u x - ∫ y, u y ∂μ| ^ p) μ) :
    moment u p μ ≤ (b-a)^p := by
  have lo : a ≤ ∫ x, u x ∂μ := by
    simpa using integral_mono_ae (integrable_const a) hu ha
  have up : (∫ x, u x ∂μ) ≤ b := by
    simpa using integral_mono_ae hu (integrable_const b) hb
  unfold moment
  calc
    _ ≤ ∫ _ : X, (b-a)^p ∂μ := by
      refine integral_mono_ae hi (integrable_const _) ?_
      filter_upwards [ha,hb] with x hx hy
      exact rpow_le_rpow (abs_nonneg _) (abs_le.mpr
        ⟨by linarith only [hx,up],by linarith only [hy,lo]⟩) hp
    _ = _ := by simp

theorem jensen [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hu : Integrable u μ) (a : ℝ)
    (hi : Integrable (fun x => |u x - a| ^ p) μ) :
    |(∫ y, u y ∂μ) - a| ^ p ≤ ∫ x, |u x - a| ^ p ∂μ := by
  have h0 := zero_le_one.trans hp
  have he : (∫ x, u x - a ∂μ) = (∫ y, u y ∂μ) - a := by
    rw [integral_sub hu (integrable_const _)]
    simp
  rw [← he]
  apply (rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs h0).trans
  exact (convexOn_rpow hp).map_integral_le (continuous_rpow_const h0).continuousOn
    isClosed_Ici (Eventually.of_forall fun _ => abs_nonneg _)
    (hu.sub (integrable_const a)).abs hi

theorem compare [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hd : μ ≤ ENNReal.ofReal C • ν) (hu : Integrable u μ)
    (hi : Integrable (fun x => |u x - ∫ y, u y ∂ν| ^ p) ν) :
    |(∫ x, u x ∂μ) - (∫ y, u y ∂ν)| ^ p ≤ C * moment u p ν := by
  have hs := hi.smul_measure (ENNReal.ofReal_ne_top (r := C))
  apply (jensen hp hu _ (hs.mono_measure hd)).trans
  have h := integral_mono_measure hd (Eventually.of_forall fun _ =>
    rpow_nonneg (abs_nonneg _) p) hs
  rwa [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul] at h

theorem decay [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hd : μ ≤ ENNReal.ofReal C • ν) (hu : Integrable u μ)
    (hi : Integrable (fun x => |u x - ∫ y, u y ∂ν| ^ p) ν)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (bound : moment u p ν ≤ K * r^(β*p)) :
    dist (∫ x, u x ∂μ) (∫ y, u y ∂ν) ≤ (C*K)^p⁻¹ * r^β := by
  have hp' := zero_lt_one.trans_le hp
  rw [Real.dist_eq, ← rpow_le_rpow_iff (abs_nonneg _) (by positivity) hp',
    mul_rpow (by positivity) (by positivity),rpow_inv_rpow (by positivity) hp'.ne',
    ← rpow_mul hr,mul_assoc C K]
  exact (compare hp hC hd hu hi).trans (mul_le_mul_of_nonneg_left bound hC)

end NonLocalLib.Kernel.Oscillation
