module

public import NonLocalLib.Application.G8MinimumMask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted derivative bound on the transition annulus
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

namespace Profile
variable [Fintype ι] (B : Profile E)

def cost (a b : ℝ) := (1 + (2*b)^a) * B.K^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cost_pos (hb : 0 < b) : 0 ≤ B.cost a b := by
  unfold cost
  positivity

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem outer_slope (h : LabelData μ Ω γ p a b s) (hr : 0 < r) (hr' : 2*r ≤ s)
    (i : ι) {x : E} (hx : dist x (p i) < r) :
    0 ≤ B.mask r p x ∧ B.mask r p x ≤ 1 ∧ ‖fderiv ℝ (B.mask r p) x‖ ≤ B.K / r := by
  have he := B.isolated h hr hr' i hx
  have hv := B.values (r⁻¹ • (x-p i))
  rw [he.eq_of_nhds,he.fderiv_eq]
  rw [fderiv_const_sub,norm_neg]
  exact ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1,B.slope hr _ _⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem weighted_slope (h : LabelData μ Ω γ p a b s) (hr : 0 < r) (hr' : 2*r ≤ s)
    (hr₁ : r ≤ 1) (i : ι) {x : E} (hx : dist x (p i) < r)
    (he : γ x = 1 + (b / dist x (p i))^a) (hγ : 0 ≤ γ x) :
    γ x * ‖fderiv ℝ (B.mask r p) x‖^2 ≤ B.cost a b * (r^(a+2))⁻¹ := by
  by_cases hi : dist x (p i) < r/2
  · rw [Scale.flat_deriv (B.zero_near h hr hr' i hi),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (B.cost_pos h.length) (by positivity)
  have hd : 0 < dist x (p i) := (half_pos hr).trans_le (not_lt.mp hi)
  have hb := h.length
  have hu : γ x ≤ (1 + (2*b)^a) / r^a := by
    rw [he,add_div,← Real.div_rpow (by positivity : 0 ≤ 2*b) hr.le]
    refine add_le_add ((one_le_div (by positivity)).mpr
      (Real.rpow_le_one hr.le hr₁ h.exponent)) ?_
    exact Real.rpow_le_rpow (by positivity)
      ((div_le_div_iff₀ hd hr).mpr (by nlinarith)) h.exponent
  apply (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) (B.outer_slope h hr hr' i hx).2.2 2)
    (sq_nonneg _) (hγ.trans hu)).trans
  rw [cost,Real.rpow_add hr,Real.rpow_two]
  exact le_of_eq (by ring)

end Profile

end NonLocalLib.Application.G8.Balls.Variational
