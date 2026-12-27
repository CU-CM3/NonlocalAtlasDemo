module

public import NonLocalLib.Application.N16
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real beta integral for the ball calculation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def beta (p q : ℝ) := Gamma p * Gamma q / Gamma (p+q)

def density (p q x : ℝ) := x^(p-1) * (1-x)^(q-1)

theorem beta_pos (hp : 0 < p) (hq : 0 < q) : 0 < beta p q :=
  div_pos (mul_pos (Gamma_pos_of_pos hp) (Gamma_pos_of_pos hq))
    (Gamma_pos_of_pos (add_pos hp hq))

theorem beta_eq (hp : 0 < p) (hq : 0 < q) :
    (∫ x in (0:ℝ)..1, density p q x) = beta p q := by
  have he : Complex.betaIntegral p q = ((∫ x in (0:ℝ)..1, density p q x) : ℝ) := by
    rw [Complex.betaIntegral,← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [density]
    rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    rfl
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=p) (t:=q) hp hq
  rw [he,← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj] at h
  rw [beta,eq_div_iff (Gamma_pos_of_pos (add_pos hp hq)).ne',h,mul_comm]

theorem beta_int (hp : 0 < p) (hq : 0 < q) : IntervalIntegrable (density p q) volume 0 1 := by
  by_contra h
  have h' := intervalIntegral.integral_undef h
  rw [beta_eq hp hq] at h'
  exact (beta_pos hp hq).ne' h'

end NonLocalLib.Application.N16.Jacobi
