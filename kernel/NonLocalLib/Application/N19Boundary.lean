module

public import NonLocalLib.Kernel.PowerWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N19 · Anisotropic estimates at a lateral boundary

Nochetto–Otárola–Salgado, §4.2.4. The corner (0,0) lies on the
lateral Dirichlet side and the weighted face. The slice calculation
below applies at either endpoint of the Dirichlet side.
-/
@[expose] public section
noncomputable section
open NonLocalLib.Kernel.PowerWeight MeasureTheory
namespace NonLocalLib.Application.N19Boundary

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- claim: N19-t4-8@1
/-- Theorem 4.8, (4.50)–(4.51), pp. 31–32. The first and third
vertical basis derivatives cancel on a rectangle. For a layer of
height b, the exact product of the two weight integrals absorbs
the factor 1/b, leaving a horizontal factor a on the mixed term.
The nodal bounds and the remainder at vertex four are inputs.
This calculation treats the vertical part in the first layer. -/
theorem vertical {α a b M R : ℝ} (hl : -1 < α) (hr : α < 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 ≤ M)
    (D₁ D₃ D₄ : F) (c₁ c₃ e₄ : ℝ) (opposite : D₁ = -D₃)
    (nodal : |c₃ - c₁| ≤ Real.sqrt a * Real.sqrt (mass 0 b (-α)) * M)
    (basis : ‖D₃‖ ≤ Real.sqrt a * Real.sqrt (mass 0 b α) / b)
    (last : |e₄| * ‖D₄‖ ≤ R) :
    ‖c₁ • D₁ + c₃ • D₃ + e₄ • D₄‖ ≤ a * M / Real.sqrt (1 - α ^ 2) + R := by
  rw [opposite, smul_neg, neg_add_eq_sub, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine add_le_add ((mul_le_mul nodal basis (norm_nonneg _) (by positivity)).trans ?_) last
  have root : Real.sqrt (mass 0 b (-α)) * Real.sqrt (mass 0 b α) =
      b / Real.sqrt (1 - α ^ 2) := by
    rw [mul_comm, ← Real.sqrt_mul (mass_nonneg le_rfl hb.le α),
      endpoint hl hr hb.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb.le]
  calc
    _ = Real.sqrt a ^ 2 * M *
      (Real.sqrt (mass 0 b (-α)) * Real.sqrt (mass 0 b α)) / b := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt ha, root, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hb.ne']

#print axioms vertical

variable {Ω : Type*} [MeasurableSpace Ω]

-- claim: N19-t4-9@1
/-- Theorem 4.9, p. 33, (4.53). Derive the boundary Taylor coefficient
from the zero trace on almost every horizontal slice. Here X, Y are
patch coordinates, W the horizontal sections and dy the vertical
derivative of w. Assume the slice representatives are absolutely
continuous and both integrands are integrable. The weighted patch
estimates following this identity are separate. -/
theorem anchor (μ : Measure Ω) (W : Ω → ℝ → ℝ) (X Y dy ψ : Ω → ℝ) (v : ℝ)
    (hac : ∀ᵐ z ∂μ, AbsolutelyContinuousOnInterval (W z) 0 (X z))
    (zeroTrace : ∀ᵐ z ∂μ, W z 0 = 0)
    (h₁ : Integrable (fun z => W z (X z) * ψ z) μ)
    (h₂ : Integrable (fun z => ((0 - X z) * deriv (W z) (X z) + (v - Y z) * dy z) * ψ z) μ) :
    (∫ z, (W z (X z) + (0 - X z) * deriv (W z) (X z) + (v - Y z) * dy z) * ψ z ∂μ) =
      (∫ z, (∫ s in (0 : ℝ)..X z, deriv (W z) s) * ψ z ∂μ) +
      ∫ z, ((0 - X z) * deriv (W z) (X z) + (v - Y z) * dy z) * ψ z ∂μ := by
  have eq : (∫ z, (∫ s in (0 : ℝ)..X z, deriv (W z) s) * ψ z ∂μ) =
      ∫ z, W z (X z) * ψ z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hac, zeroTrace] with z ha ht
    rw [ha.integral_deriv_eq_sub, ht, sub_zero]
  rw [eq, ← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with z
  ring

#print axioms anchor

end NonLocalLib.Application.N19Boundary
