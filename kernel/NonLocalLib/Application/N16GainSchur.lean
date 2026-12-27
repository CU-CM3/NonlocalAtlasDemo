module

public import NonLocalLib.Application.N16GainSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · A weighted integral estimate for a localized Fourier transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {H B : C9.Space n → ℝ}

theorem average_aux {f : X → ℂ} {L : ℝ} (hf : Integrable f) (ha : 0 ≤ a)
    (hi : Integrable H) (hp : ∀ x, 0 ≤ H x)
    (hj : Integrable (fun x => H x * (B x)^2)) (hL : 0 < L)
    (hb : (∫ x, H x) ≤ L) (h : ∀ x, a*‖f x‖ ≤ H x * B x) :
    (a*‖∫ x, f x‖)^2 ≤ L * ∫ x, H x * (B x)^2 := by
  let d := a*‖∫ x, f x‖
  have hd : 0 ≤ d := mul_nonneg ha (norm_nonneg _)
  have hm : 2*L*d^2 ≤ ∫ x, 2*L*d*a*‖f x‖ := by
    rw [integral_const_mul]
    have he : 2*L*d^2 = 2*L*d*a*‖∫ x, f x‖ := by unfold d; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have he := integral_add (hi.const_mul (d^2)) (hj.const_mul (L^2))
  simp only [integral_const_mul] at he
  have hpoint : ∀ x, 2*L*d*a*‖f x‖ ≤ d^2*H x + L^2*(H x * (B x)^2) := by
    intro x
    have h₁ := mul_le_mul_of_nonneg_left (h x) (show 0 ≤ 2*L*d by positivity)
    have h₂ := mul_nonneg (hp x) (sq_nonneg (d-L*B x))
    linarith only [h₁,h₂]
  have hm' : (∫ x, 2*L*d*a*‖f x‖) ≤ ∫ x, d^2*H x + L^2*(H x * B x ^ 2) := by
    have hi' : Integrable (fun x => 2*L*d*a*‖f x‖) := hf.norm.const_mul (2*L*d*a)
    have hj' : Integrable (fun x => d^2*H x + L^2*(H x * B x ^ 2)) :=
      (hi.const_mul (d^2)).add (hj.const_mul (L^2))
    apply integral_mono_ae hi' hj'
    filter_upwards with x using hpoint x
  have hfinal := hm.trans (hm'.trans he.le)
  have hh : d^2 ≤ L * ∫ x, H x * B x ^ 2 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hfinal,mul_le_mul_of_nonneg_left hb (sq_nonneg d)]
  exact hh

theorem average_bound {f : X → ℂ} {L : ℝ} (ha : 0 ≤ a)
    (hi : Integrable H) (hp : ∀ x, 0 ≤ H x)
    (hj : Integrable (fun x => H x * (B x)^2)) (hL : 0 < L)
    (hb : (∫ x, H x) ≤ L) (h : ∀ x, a*‖f x‖ ≤ H x * B x) :
    (a*‖∫ x, f x‖)^2 ≤ L * ∫ x, H x * (B x)^2 := by
  by_cases hf : Integrable f
  · exact average_aux hf ha hi hp hj hL hb h
  rw [integral_undef hf,norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg hL.le (integral_nonneg fun x => mul_nonneg (hp x) (sq_nonneg _))

#print axioms average_aux
#print axioms average_bound

end NonLocalLib.Application.N16.Gain
