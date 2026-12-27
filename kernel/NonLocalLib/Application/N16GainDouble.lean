module

public import NonLocalLib.Application.N16GainPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Integrable exchange formula for a localized energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

def entry (s : ℝ) (κ U V : X → ℂ) (p : X × X) :=
  P s p.1 * pair (κ (p.1-p.2)*U p.2) (V p.1)

theorem product_major (ha : -1 ≤ a) (hb : a ≤ 1) (κ U V : X → ℂ) (x y : X) :
    W a x ^ 2 * |pair (κ (x-y)*U y) (V x)| ≤
      major κ (x-y) * (mass a U y + mass a V x) := by
  have h := Mask.weight_bound ha hb κ U x y
  have hm := mul_le_mul_of_nonneg_right h (mul_nonneg (W_pos a x).le (norm_nonneg (V x)))
  have hy := young (u := W a y * ‖U y‖) (v := W a x * ‖V x‖) one_pos
  rw [inv_one,one_mul,one_mul] at hy
  have ht := mul_le_mul_of_nonneg_left hy (major_nn κ (x-y))
  have hp := mul_le_mul_of_nonneg_left (pair_bound (κ (x-y)*U y) (V x)) (sq_nonneg (W a x))
  unfold mass
  linarith only [hm,ht,hp]

theorem entry_int (hs : 0 < s) (hl : s < 1) (hk : Mask κ) (hu : Reg s U) (hv : Reg s V) :
    Integrable (entry s κ U V) μ₂ := by
  have hl' := left_int hk.mm (mass_meas s hv.meas) hk.moment hv.finite
  have hr := right_int hk.mm (mass_meas s hu.meas) hk.moment hu.finite
  have hm : Measurable (entry s κ U V) := by
    have h₁ := hu.meas
    have h₂ := hv.meas
    have h₃ := hk.meas
    have h₄ := P_meas (n := n) s
    unfold entry pair
    fun_prop
  apply (hr.add hl').mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [entry,Real.norm_eq_abs,abs_mul,abs_of_nonneg (P_nn _ _),Pi.add_apply,right,left,← mul_add]
  exact (mul_le_mul_of_nonneg_right (P_control hs.le p.1) (abs_nonneg _)).trans
    (product_major (by linarith) hl.le κ U V _ _)

theorem conv_int (hk : Mask κ) (hu : Reg s U) (hs : 0 ≤ s) :
    ∀ᵐ x, Integrable fun y => κ (x-y)*U y := by
  have hh : Integrable (fun x => ‖κ x‖) := by
    refine hk.moment.mono' hk.meas.norm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    unfold major
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith only [rad_one x])
  have hf : Integrable (right (fun x => ‖κ x‖) (mass 0 U)) μ₂ :=
    right_int hk.meas.norm (mass_meas _ hu.meas) hh (hu.lower hs).finite
  filter_upwards [hf.prod_right_ae] with x hx
  have hm := (hk.meas.comp (measurable_const (a := x) |>.sub measurable_id)).mul hu.meas
  apply ((hh.comp_sub_left x).add hx).mono' hm.aestronglyMeasurable
  filter_upwards with y
  change ‖κ (x-y)*U y‖ ≤ ‖κ (x-y)‖ + ‖κ (x-y)‖ * mass 0 U y
  rw [norm_mul,mass_zero,← mul_one (‖κ (x-y)‖)]
  have h := mul_le_mul_of_nonneg_left (show ‖U y‖ ≤ 1 + ‖U y‖^2 by
    nlinarith only [sq_nonneg (‖U y‖-1/2)]) (norm_nonneg (κ (x-y)))
  linarith only [h]

end NonLocalLib.Application.N16.Gain
