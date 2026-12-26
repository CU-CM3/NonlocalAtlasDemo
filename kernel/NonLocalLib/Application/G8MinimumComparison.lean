module

public import NonLocalLib.Application.G8MinimumAlgebra
public import NonLocalLib.Application.G8MinimumLocal
public import NonLocalLib.Application.G8MinimumVanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of a masked jet with the weighted target
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compare_sq (v w : ℝ) (P Q D : F) {t c A M J : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hM : 1 ≤ M) (hcM : c ≤ M) (hd : c * ‖D‖^2 ≤ A * J) (hd' : c * ‖D‖^2 ≤ M)
    (hJ : 0 ≤ J) :
    (v-t*w)^2 + c * ‖P - (t • Q + w • D)‖^2 ≤
      4 * (1+A) * (v^2 + c * ‖P‖^2 + J * v^2) +
        8*M * ((v-w)^2 + ‖P-Q‖^2) := by
  have hv : (v-t*w)^2 ≤ 2*v^2 + 2*(v-w)^2 := by
    simpa only [smul_eq_mul,Real.norm_eq_abs,sq_abs] using interpolate_sq v w ht ht'
  have hg := mul_le_mul_of_nonneg_left (jet_estimate v w P Q D ht ht') hc
  have hm := mul_le_mul_of_nonneg_right hcM (sq_nonneg ‖P-Q‖)
  have h₁ := mul_le_mul_of_nonneg_right hd (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right hd' (sq_nonneg (v-w))
  have h₃ := mul_le_mul_of_nonneg_right hM (sq_nonneg (v-w))
  have h₄ : 0 ≤ A * (v^2 + c * ‖P‖^2) := by positivity
  have h₅ : 0 ≤ M * ‖P - Q‖ ^ 2 := by have := zero_le_one.trans hM; positivity
  have h₆ : 0 ≤ J*v^2 := by positivity
  linarith only [hv,hg,hm,h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (v-w),sq_nonneg v]

end

def leftCost (B : Profile E) (a b : ℝ) := 4 * (1+B.cost a b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem zero_case (B : Profile E) (hb : 0 < b) (hγ : 0 ≤ γ z) (hr : 0 < r) :
    u z^2 + γ z * ‖G z‖^2 ≤ leftCost B a b * loss a r γ u G z := by
  have hB := B.cost_pos (a := a) hb
  unfold leftCost loss
  apply le_trans (le_add_of_nonneg_right (show 0 ≤ (r^(a+2))⁻¹*u z^2 by positivity))
  exact le_mul_of_one_le_left (by positivity) (by linarith)

end NonLocalLib.Application.G8.Balls.Variational
