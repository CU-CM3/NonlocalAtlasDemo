module

public import NonLocalLib.Application.C9RotationTrim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover an Lp bound from testing only against the conjugate exponent in L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem size_congr (r : ℝ) (h : f =ᵐ[volume] u) : size r f = size r u := by
  rw [size,size,eLpNorm_congr_ae h]

theorem size_limit {f : ℕ → X → ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ k, InP r (f k)) (hb : ∀ k, size r (f k) ≤ C)
    (hm : AEStronglyMeasurable u volume)
    (ht : ∀ᵐ x, Tendsto (fun k => f k x) atTop (𝓝 (u x))) :
    InP r u ∧ size r u ≤ C := by
  have he : eLpNorm u (ENNReal.ofReal r) volume ≤ ENNReal.ofReal C := by
    refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun k => (h k).aestronglyMeasurable) hm ht
    filter_upwards with k
    exact (ENNReal.le_ofReal_iff_toReal_le (h k).eLpNorm_ne_top hC).mpr (hb k)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne').mpr
    (he.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)⟩

theorem by_pairing (h : r.HolderConjugate a) (hC : 0 ≤ C)
    (hb : ∀ V : Field n, InP a V → |∫ x, U x*V x| ≤ C * size a V) :
    InP r U ∧ size r U ≤ C := by
  have hr := exp_pos h
  refine size_limit (f:=trim U) hr hC (fun k => trim_mem U k _)
    ?_ (Lp.memLp _).aestronglyMeasurable (ae_of_all _ (trim_lim U))
  intro k
  let f := trim U k
  let v := fun x => dualPower r (f x)
  have hi : InP a v := trim_dp (exp_gt h) U k _
  let V := (trim_dp (exp_gt h) U k 2).toLp _
  have hv : (V : X → ℝ) =ᵐ[volume] v := MemLp.coeFn_toLp _
  have b := hb V (hi.ae_eq hv.symm)
  have he : (∫ x, U x*V x) = moment r f := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
    exact trim_dot (exp_gt h) U k x
  have he' : moment a v = moment r f := by
    apply integral_congr_ae
    filter_upwards with x
    rw [show v x = dualPower r (f x) from rfl,dp_norm (exp_gt h),
      ← Real.rpow_mul (norm_nonneg _),h.sub_one_mul_conj]
  rw [he,abs_of_nonneg (moment_nn _ _),size_congr a hv,size_moment (exp_pos h.symm) hi,he'] at b
  rw [size_moment hr (trim_mem U k _)]
  by_cases hz : moment r f = 0
  · simp only [show trim U k = f from rfl,hz,Real.zero_rpow (inv_pos.mpr hr).ne',hC]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (lt_of_le_of_ne (moment_nn r f) (Ne.symm hz)) a⁻¹)
  rw [← Real.rpow_add' (moment_nn _ _) (h.inv_add_inv_eq_one.trans_ne one_ne_zero),
    h.inv_add_inv_eq_one,Real.rpow_one]
  exact b

end NonLocalLib.Application.C9.Rotation
