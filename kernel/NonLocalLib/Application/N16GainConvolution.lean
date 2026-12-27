module

public import NonLocalLib.Application.N16GainExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Stability under frequency convolution with a fast decaying kernel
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

def major (κ : X → ℂ) (x : X) := 4 * rad x ^ 2 * ‖κ x‖

theorem major_nn (κ : X → ℂ) (x : X) : 0 ≤ major κ x := by unfold major;positivity

structure Mask (κ : X → ℂ) : Prop where
  meas : Measurable κ
  moment : Integrable (major κ)
  herm : ∀ x, κ (-x) = conj (κ x)

def size (κ : X → ℂ) := (∫ z, major κ z) + 1

theorem size_pos (κ : X → ℂ) : 0 < size κ :=
  add_pos_of_nonneg_of_pos (integral_nonneg (major_nn _)) one_pos

def conv (κ U : X → ℂ) (x : X) := ∫ y, κ (x-y) * U y

namespace Mask
variable (hk : Mask κ)

theorem mm (hk : Mask κ) : Measurable (major κ) := by
  have h := hk.meas
  unfold major rad
  fun_prop

theorem weight_bound (ha : -1 ≤ a) (hb : a ≤ 1) (κ U : X → ℂ) (x y : X) :
    W a x * ‖κ (x-y)*U y‖ ≤ major κ (x-y) * (W a y * ‖U y‖) := by
  have he : W a x ≤ 4*rad (x-y)^2 * W a y := by
    refine (W_ratio ha hb x y).trans (mul_le_mul_of_nonneg_right ?_ (W_pos _ _).le)
    nlinarith only [rad_one (x-y)]
  rw [norm_mul,major]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (norm_nonneg (κ (x-y))) (norm_nonneg (U y)))]

include hk

theorem bound (ha : -1 ≤ a) (hb : a ≤ 1) (hu : Reg a U) (hv : Measurable V)
    (he : V = conv κ U) :
    Reg a V ∧ (∫ x, mass a V x) ≤ (size κ)^2 * ∫ y, mass a U y := by
  let g := right (major κ) (mass a U)
  have hg : Integrable g μ₂ := right_int hk.mm (mass_meas _ hu.meas) hk.moment hu.finite
  have hi : Integrable (fun x => ∫ y, g (x,y)) := hg.integral_prod_left
  have h₀ : (∫ z, major κ z) ≤ size κ := le_add_of_nonneg_right zero_le_one
  have h : ∀ᵐ x, mass a V x ≤ size κ * (∫ y, g (x,y)) := by
    filter_upwards [hg.prod_right_ae] with x hx
    rw [he,mass,conv]
    refine average_bound (B := fun y => W a y * ‖U y‖) (W_pos _ _).le
      (hk.moment.comp_sub_left x) (fun _ => major_nn _ _) hx (size_pos κ) ?_
      (weight_bound ha hb κ U x)
    rw [integral_sub_left_eq_self]
    exact h₀
  have hm : Integrable (mass a V) := by
    apply (hi.const_mul (size κ)).mono' (mass_meas a hv).aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (mass_nn _ _ _)]
    exact hx
  refine ⟨⟨hv,hm⟩,(integral_mono_ae hm (hi.const_mul _) h).trans ?_⟩
  rw [integral_const_mul,← integral_prod _ hg,right_eq hg,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀
    (integral_nonneg (mass_nn _ _))) (size_pos _).le

end Mask

end NonLocalLib.Application.N16.Gain
