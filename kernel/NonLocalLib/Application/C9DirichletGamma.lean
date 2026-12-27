module

public import NonLocalLib.Application.C9DirichletWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace representation of the Bessel multiplier in the paper's scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


/-- Positive density in the parameter δ used on page 11. -/
def gammaWeight (s t : ℝ) :=
  ((4*π)^(s/2) * Real.Gamma (s/2))⁻¹ * (t^(s/2-1) * Real.exp (-((4*π)⁻¹*t)))

theorem gammaWeight_pos (hs : 0 < s) (ht : 0 < t) : 0 < gammaWeight s t := by
  have h := Real.Gamma_pos_of_pos (half_pos hs)
  unfold gammaWeight
  positivity

theorem laplace_mask (hs : 0 < s) (ξ : X) :
    (∫ t in Ioi (0:ℝ), gammaWeight s t * heat t ξ) = mask s ξ := by
  have hr : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  have h (t : ℝ) : gammaWeight s t * heat t ξ = ((4*π)^(s/2) * Real.Gamma (s/2))⁻¹ *
      (t^(s/2-1) * Real.exp (-(((1+freqSq ξ)/(4*π))*t))) := by
    rw [gammaWeight,heat,mul_assoc,mul_assoc,← Real.exp_add]
    congr 3
    unfold freqSq
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs) (by positivity),
    one_div,inv_div,Real.div_rpow (by positivity) hr.le,mask,Real.rpow_neg hr.le]
  have hΓ := Real.Gamma_pos_of_pos (half_pos hs)
  field_simp

theorem gammaWeight_one (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), gammaWeight s t) = 1 := by
  simpa [heat,mask,freqSq] using laplace_mask hs (0 : Space 1)

theorem gammaWeight_int (hs : 0 < s) :
    IntegrableOn (gammaWeight s) (Ioi 0) := by
  by_contra h
  exact ((gammaWeight_one hs).trans_ne one_ne_zero) (integral_undef h)

/-- The Gaussian factor of g_s has integral one. -/
def gauss (t : ℝ) (x : X) := amplitude n t * heat t⁻¹ x

theorem gauss_int (n : ℕ) (ht : 0 < t) : Integrable (gauss (n:=n) t) := by
  have hi := (integrableG n (inv_pos.mpr ht)).norm.const_mul (amplitude n t)
  simp only [Gnorm] at hi
  exact hi

theorem gauss_symbol (n : ℕ) (ht : 0 < t) (ξ : Space n) :
    𝓕 (toC (gauss t)) ξ = G t ξ := by
  have h : toC (gauss t (n:=n)) = fun x => (amplitude n t : ℂ) * G t⁻¹ x := by
    funext x
    simp [toC,gauss,G]
  rw [h,← phaseIntegral]
  simp only [← mul_assoc,mul_comm _ (amplitude n t : ℂ)]
  simp only [mul_assoc,integral_const_mul,phaseIntegral,fourierG n (inv_pos.mpr ht),inv_inv]
  rw [← mul_assoc,← Complex.ofReal_mul,amplitude,amplitude,Real.inv_rpow ht.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne',Complex.ofReal_one,one_mul]

theorem gauss_one (n : ℕ) (ht : 0 < t) :
    (∫ x : Space n, gauss t x) = 1 := by
  have h := gauss_symbol n ht 0
  rw [← phaseIntegral] at h
  apply Complex.ofReal_injective
  simpa [toC,phase,G,heat,integral_complex_ofReal] using h

end NonLocalLib.Application.C9.Dirichlet
