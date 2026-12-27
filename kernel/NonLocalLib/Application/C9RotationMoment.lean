module

public import NonLocalLib.Application.C9RotationCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even moments of an analytic signal control its real component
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

theorem even_bound {m : ℕ} (hm : Even m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ^ m ≤ 2 * (z^m).re + C * |z.im| ^ m := by
  have hc : Continuous (fun t : ℝ => 2*((1 + (t:ℂ) * Complex.I)^m).re) := by fun_prop
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) 1 one_pos
  let a := r⁻¹+1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨3*a^m,by positivity,?_⟩
  intro z
  by_cases hx : |z.im| < r * |z.re|
  · have he : z.re ≠ 0 := by
      intro he
      rw [he,abs_zero,mul_zero] at hx
      exact not_lt_of_ge (abs_nonneg _) hx
    have hi := h (x:=z.im/z.re) (by
      rw [Real.dist_eq,sub_zero,abs_div,div_lt_iff₀ (abs_pos.mpr he)]
      exact hx)
    simp only [Real.dist_eq,Complex.ofReal_zero,zero_mul,add_zero,one_pow,Complex.one_re,
      mul_one] at hi
    have hz : z = (z.re:ℂ) * (1 + (↑(z.im/z.re) : ℂ)*Complex.I) := by
      rw [mul_add,mul_one,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ he,Complex.re_add_im]
    have h1 : |z.re| ^ m ≤ 2*(z^m).re := by
      conv_rhs => rw [hz,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
      rw [hm.pow_abs]
      have ha' := mul_le_mul_of_nonneg_left (show 1 ≤ 2*((1+ (↑(z.im/z.re) : ℂ) *
        Complex.I)^m).re by linarith [(abs_lt.mp hi).1]) (hm.pow_nonneg z.re)
      linarith only [ha']
    exact le_add_of_le_of_nonneg h1 (by positivity)
  have hx' : |z.re| ≤ r⁻¹ * |z.im| := (le_inv_mul_iff₀ hr).mpr (not_lt.mp hx)
  have hz : ‖z‖ ≤ a*|z.im| := by unfold a; linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hz m
  rw [mul_pow] at hpow
  have hlow := (neg_le_abs (z^m).re).trans (Complex.abs_re_le_norm (z^m))
  rw [norm_pow] at hlow
  linarith only [hpow,hlow,pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) m]

end NonLocalLib.Application.C9.Rotation
