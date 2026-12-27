module

public import NonLocalLib.Application.C9RotationGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Gaussian average of signs gives the Riesz multiplier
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

variable [NeZero n]

omit [NeZero n] in
theorem dot_sign (x : ℝ) : x * polarity x = |x| := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [polarity,h,abs_of_neg h]
  · simp [h]
  simp [polarity,h,not_lt.mpr h.le,abs_of_pos h]

theorem signed_unit (ξ : X) (h : ξ ≠ 0) :
    (∫ d, signed ξ (‖ξ‖⁻¹ • ξ) d) = mass n := by
  refine Eq.trans ?_ (mass_eq (‖ξ‖⁻¹ • ξ) (norm_smul_inv_norm (𝕜:=ℝ) h))
  apply integral_congr_ae
  filter_upwards with d
  have h1 : 0 ≤ heat 1 d := by unfold heat; positivity
  simp only [signed,weight,real_inner_smul_left]
  rw [abs_mul,abs_mul,abs_of_nonneg h1,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),← dot_sign]
  ring

theorem directional (ξ : X) (j : Fin n) :
    (∫ d, signed ξ (C9.axis j) d) = mass n * unitCoord ξ j := by
  by_cases h : ξ = 0
  · simp [h,signed,unitCoord,polarity]
  let v := ‖ξ‖⁻¹ • ξ
  let c := unitCoord ξ j
  let e := C9.axis j
  have hp : ⟪e-c • v,ξ⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left]
    unfold e C9.axis v c unitCoord
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,EuclideanSpace.basisFun_inner]
    have hn := norm_ne_zero_iff.mpr h
    field_simp
    ring
  have he : signed ξ (e-c • v) = fun d => signed ξ e d - c * signed ξ v d := by
    funext d
    simp only [signed,weight,inner_sub_left,real_inner_smul_left]
    ring
  have z := signed_perp _ _ hp
  rw [he,integral_sub (signed_int ξ e) ((signed_int ξ v).const_mul c),integral_const_mul] at z
  rw [← signed_unit ξ h,mul_comm]
  exact sub_eq_zero.mp z

def rieszM (j : Fin n) (ξ : X) := -Complex.I * (unitCoord ξ j : ℂ)

theorem direction_symbol (ξ : X) (j : Fin n) :
    (∫ d, (weight (C9.axis j) d : ℂ) * signM d ξ) = (mass n : ℂ) * rieszM j ξ := by
  have e (d : X) : (weight (C9.axis j) d : ℂ) * signM d ξ =
      -Complex.I * (signed ξ (C9.axis j) d : ℂ) := by
    simp only [signM,signed,Complex.ofReal_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul,integral_complex_ofReal,directional,Complex.ofReal_mul,rieszM]
  ring

end NonLocalLib.Application.C9.Rotation
