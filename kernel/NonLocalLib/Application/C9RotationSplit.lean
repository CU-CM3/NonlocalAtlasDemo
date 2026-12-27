module

public import NonLocalLib.Application.C9RotationDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An L² split at level t gives both endpoint inputs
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

local notation "dt" => (volume.restrict (Ioi (0:ℝ)))
variable {m : ℝ}


def slice (r a t : ℝ) (V : Field n) (x : X) := t^(r-a-1) * ‖V x‖^a

theorem split_ae (ha : 0 < a) (hl : a < r) (hm : r < m) (U : Field n) (t : ℝ) :
    ∃ V W : Field n, U = V + W ∧
      profile r a U t =ᵐ[volume] slice r a t V ∧
      profile r m U t =ᵐ[volume] slice r m t W := by
  let S := {x : X | t ≤ ‖U x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const (Lp.stronglyMeasurable U).measurable.norm
  let V := ((Lp.memLp U).indicator hS.nullMeasurableSet).toLp _
  let W := ((Lp.memLp U).indicator hS.compl.nullMeasurableSet).toLp _
  have hv : (V : X → ℝ) =ᵐ[volume] S.indicator U := MemLp.coeFn_toLp _
  have hw : (W : X → ℝ) =ᵐ[volume] Sᶜ.indicator U := MemLp.coeFn_toLp _
  refine ⟨V,W,Lp.ext ?_,?_,?_⟩
  · filter_upwards [hv,hw,Lp.coeFn_add V W] with x hx hy h
    rw [h,Pi.add_apply,hx,hy]
    by_cases hs : x ∈ S <;> simp [hs]
  · filter_upwards [hv] with x hx
    rw [slice,hx]
    by_cases hs : t ≤ ‖U x‖
    · rw [indicator_of_mem (show x ∈ S from hs)]
      simp only [profile,layer,ite_eq_left hl,ite_eq_left hs]
    rw [indicator_of_notMem (show x ∉ S from hs)]
    simp only [profile,layer,ite_eq_left hl,ite_eq_right hs,norm_zero,Real.zero_rpow ha.ne',mul_zero]
  filter_upwards [hw] with x hx
  rw [slice,hx]
  have h := (ha.trans hl).trans hm
  by_cases hs : t ≤ ‖U x‖
  · rw [indicator_of_notMem (show x ∉ Sᶜ from fun h => h hs)]
    simp only [profile,layer,ite_eq_right (not_lt.mpr hm.le),ite_eq_right (not_lt.mpr hs),
      norm_zero,Real.zero_rpow h.ne',mul_zero]
  rw [indicator_of_mem (show x ∈ Sᶜ from hs)]
  simp only [profile,layer,ite_eq_right (not_lt.mpr hm.le),ite_eq_left (not_le.mp hs)]

theorem slice_input {U V : Field n} (ha : 0 < a) (ht : 0 < t)
    (hi : Integrable (profile r a U t)) (he : profile r a U t =ᵐ[volume] slice r a t V) :
    InP a V ∧ massAt r a U t = t^(r-a-1) * moment a V := by
  constructor
  · apply (mem_iff ha (Lp.memLp _).aestronglyMeasurable).mpr
    apply ((hi.congr he).const_mul (t^(r-a-1))⁻¹).congr
    filter_upwards with x
    rw [slice,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']
  rw [massAt,integral_congr_ae he]
  exact integral_const_mul _ _

theorem split_norm (hr : 0 < r) (ha : 0 < a) (ht : 0 < t)
    {x y : ℝ} (hx : t ≤ 2*‖x‖) (hy : t ≤ ‖y‖) :
    layer r 0 ‖y‖ t ≤ (2:ℝ)^a * (t^(r-a-1)*‖x‖^a) := by
  simp only [layer,ite_eq_left hr,ite_eq_left hy,Real.rpow_zero,mul_one,sub_zero]
  have hp := Real.rpow_le_rpow ht.le hx ha.le
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hp
  refine le_trans (b:=t^(r-a-1)*t^a) ?_ ((mul_le_mul_of_nonneg_left hp
    (Real.rpow_pos_of_pos ht _).le).trans_eq (by ring))
  rw [← Real.rpow_add ht,show r-a-1+a = r-1 by ring]

end NonLocalLib.Application.C9.Rotation
