module

public import NonLocalLib.Application.C9WeightedColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted strong-type estimate for the absolute Riesz potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem weight_meas (s : ℝ) : Measurable (weight (n:=n) s) := measurable_norm.pow_const _

variable [NeZero n]

theorem estimate (hs : 0 < s) (hb : s < b) (hn : b < n)
    (hc : r.HolderConjugate a) (hd : s < offset s b r) (he : offset s b r < n)
    (hf : Measurable f) (hi : InP r f) (hu : Measurable u) (h : Controls s f u) :
    InP r (fun x => weight s x * u x) ∧
    moment r (fun x => weight s x * u x) ≤
      (schur n s b ^ (a⁻¹*r) * schur n s (offset s b r)) * moment r f := by
  obtain ⟨hx,hj,hh⟩ := columns hs hd he (exp_pos hc) hf hi
  let D := schur n s b ^ (a⁻¹*r)
  have hd' : 0 ≤ D := Real.rpow_nonneg (schur_nn hs hb hn) _
  let v := fun x => weight s x * u x
  have hm : Measurable v := (weight_meas s).mul hu
  have hw : ∀ᵐ x, ‖v x‖^r ≤ D * ∫ y, cost s (offset s b r) r f x y := by
    filter_upwards [hx,outside (0:X)] with x hi' h0
    exact weighted_point hs hb hn hc h h0 hi'
  have hv : Integrable (fun x => ‖v x‖^r) := by
    apply (hj.const_mul D).mono' (hm.norm.pow_const _).aestronglyMeasurable
    filter_upwards [hw] with x hx'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx'
  refine ⟨(mem_iff (exp_pos hc) hm.aestronglyMeasurable).mpr hv,?_⟩
  refine (integral_mono_ae hv (hj.const_mul D) hw).trans ?_
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hd'

theorem weighted_bound (hs : 0 < s) (hr : 1 < r) (hsub : s*r < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : X → ℝ, Measurable f → InP r f → Measurable u →
      Controls s f u → InP r (fun x => weight s x * u x) ∧
        size r (fun x => weight s x * u x) ≤ C * size r f := by
  have hc := conj_ex hr
  obtain ⟨hb,hn,hd,he⟩ := choice hr hsub
  let A := schur n s (n/r) ^ ((r/(r-1))⁻¹*r) * schur n s (offset s (n/r) r)
  have ha : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (schur_nn hs hb hn) _) (schur_nn hs hd he)
  refine ⟨A^r⁻¹+1,by positivity,?_⟩
  intro f u hf hi hu h
  obtain ⟨hj,hk⟩ := estimate hs hb hn hc hd he hf hi hu h
  refine ⟨hj,?_⟩
  rw [size_moment (exp_pos hc) hj,size_moment (exp_pos hc) hi]
  refine (Real.rpow_le_rpow (moment_nn _ _) hk (inv_nonneg.mpr (exp_pos hc).le)).trans ?_
  rw [Real.mul_rpow ha (moment_nn _ _)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (moment_nn _ _) _)

#print axioms weighted_bound

end NonLocalLib.Application.C9.Weighted
