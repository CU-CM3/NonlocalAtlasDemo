module

public import NonLocalLib.Application.A7ThresholdMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A weighted least-squares identity at the threshold
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {a : ℝ}

def error (a b : ℝ) (x : Space) := (q x - b)^2 / D a x

theorem error_identity (ha : 0 ≤ a) (b : ℝ) :
    Integrable (error a b) μ ∧
      (∫ x, error a b x ∂μ) = variance a + (b-offset a)^2*I 0 a := by
  have he : error a b = fun x =>
      (q x^2 / D a x - (2*b)*(q x^1/D a x)) + b^2*(q x^0/D a x) := by
    funext x
    rw [error]
    ring
  have h₁ := moment_int 2 ha
  have h₂ := (moment_int 1 ha).const_mul (2*b)
  have h₃ := (moment_int 0 ha).const_mul (b^2)
  rw [he]
  refine ⟨(h₁.sub h₂).add h₃,?_⟩
  have hs : Integrable (fun x => q x^2 / D a x - 2*b*(q x^1/D a x)) μ := h₁.sub h₂
  dsimp only
  rw [integral_add hs h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul]
  change I 2 a - 2*b*I 1 a + b^2*I 0 a = _
  unfold variance offset
  have hz := (I_pos 0 ha).ne'
  field_simp
  ring

theorem variance_zero : variance 0 = 4*V/9 ∧ offset 0 = 1/3 := by
  have h₀ : I 0 0 = 5*V := by simpa [I,D,← sq] using int_inv2
  have h₁ : I 1 0 = 5*V/3 := by
    rw [I,← int_inv]
    apply integral_congr_ae
    filter_upwards [regular] with x hx
    have := hx.1
    rw [D,add_zero,pow_one]
    field_simp
  have h₂ : I 2 0 = V := by
    have he : (∫ _ : Space, (1:ℝ) ∂μ) = V := by rw [integral_const,smul_eq_mul,mul_one]; rfl
    rw [I,← he]
    apply integral_congr_ae
    filter_upwards [regular] with x hx
    rw [D,add_zero,← sq,div_self (pow_pos hx.1 _).ne']
  have hv := vol_pos
  have ho : offset 0 = 1/3 := by rw [offset,h₀,h₁]; field_simp
  refine ⟨?_,ho⟩
  rw [variance,h₂,ho,h₁]
  ring

end NonLocalLib.Application.A7.Threshold
