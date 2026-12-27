module

public import NonLocalLib.Application.C9WeightedBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cancellation of spatial weights at conjugate exponents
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


theorem exponents (h : r.HolderConjugate a) (s b : ℝ) :
    (b-s)*a⁻¹ + (-offset s b r)*r⁻¹ = -s ∧
    (-b)*a⁻¹ + (offset s b r-s)*r⁻¹ = 0 := by
  have hp := exp_pos h
  have he := (Real.holderConjugate_iff.mp h).2
  rw [show a⁻¹ = 1-r⁻¹ by linarith,offset]
  constructor <;> field_simp <;> ring

theorem bal_pow (s b a : ℝ) (x y : X) :
    (balanced s b x y)^a =
      ‖x‖^((b-s)*a) * raw s (x-y)^a * ‖y‖^((-b)*a) := by
  rw [balanced,row,weight,
    Real.mul_rpow (by positivity) (mul_nonneg (raw_nn _ _) (by positivity)),
    Real.mul_rpow (raw_nn _ _) (by positivity),← Real.rpow_mul (norm_nonneg x),
    ← Real.rpow_mul (norm_nonneg y),mul_assoc]

theorem factors (h : r.HolderConjugate a) (s b : ℝ) {x y : X} (hx : x ≠ 0)
    (hy : y ≠ 0) (he : y ≠ x) :
    (balanced s b x y)^a⁻¹ * (balanced s (offset s b r) y x)^r⁻¹ =
      weight s x * raw s (x-y) := by
  obtain ⟨h1,h2⟩ := exponents h s b
  have h3 : a⁻¹+r⁻¹ = 1 := (Real.holderConjugate_iff.mp h.symm).2
  have h4 : raw s (y-x) = raw s (x-y) := by rw [raw,raw,norm_sub_rev]
  have h5 : 0 < raw s (x-y) := Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr he.symm)) _
  rw [bal_pow,bal_pow,h4]
  calc
    _ = (‖x‖^((b-s)*a⁻¹) * ‖x‖^((-offset s b r)*r⁻¹)) *
        (raw s (x-y)^a⁻¹ * raw s (x-y)^r⁻¹) *
        (‖y‖^((-b)*a⁻¹) * ‖y‖^((offset s b r-s)*r⁻¹)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hx),← Real.rpow_add h5,
        ← Real.rpow_add (norm_pos_iff.mpr hy),h1,h2,h3,Real.rpow_one,Real.rpow_zero,mul_one,weight]

def cost (s d r : ℝ) (f : X → ℝ) (x y : X) :=
  balanced s d y x * ‖f y‖^r

theorem cost_nn (s d r : ℝ) (f : X → ℝ) (x y : X) : 0 ≤ cost s d r f x y :=
  mul_nonneg (bal_nn _ _ _ _) (by positivity)

theorem cost_meas (s d r : ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (cost s d r f)) := by
  unfold Function.uncurry cost balanced row raw weight
  fun_prop

theorem cost_factor [NeZero n] (h : r.HolderConjugate a) (s b : ℝ)
    {x : X} (hx : x ≠ 0) (f : X → ℝ) :
    ∀ᵐ y, (balanced s b x y)^a⁻¹ * (cost s (offset s b r) r f x y)^r⁻¹ =
      weight s x * (raw s (x-y) * ‖f y‖) := by
  filter_upwards [outside (0:X),outside x] with y hy he
  rw [cost,Real.mul_rpow (bal_nn _ _ _ _) (by positivity),Real.rpow_rpow_inv
    (norm_nonneg _) (exp_pos h).ne',← mul_assoc,factors h s b hx hy he,mul_assoc]

end NonLocalLib.Application.C9.Weighted
