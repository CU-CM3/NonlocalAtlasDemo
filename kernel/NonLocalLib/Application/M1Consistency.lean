module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# M1 · Consistency behind the two time stepping orders

For a smooth semidiscrete trajectory, let F represent the linear part
Δₕ(ε²Lₕ + AIₕ)u and G the remaining part Δₕ(u³ − (A+1)u).
The input expansions are at the middle sample tₙ. This is a local
consistency model, independent of the benchmark computation.
-/

@[expose] public section

noncomputable section

namespace NonLocalLib.Application.M1Consistency

-- claim: M1-result-7@1
/-- Model for (4.1) and (4.8). Assuming Taylor expansions of a smooth
semidiscrete solution, bound the unscaled one-step defects by terms
of order τ² and τ³ respectively. This exposes the cancellation for
the 3/4, 1/4 and 3/2, −1/2 weights. No uniform bounds in the spatial
grid, accumulation of errors, starting step or benchmark are proved. -/
theorem defects {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (ht : 0 < τ) (u₀ u₁ F G F' G' F₁ Fm Gm : E)
    (R A B C : E)
    (flow : u₁ = u₀ + τ • (F + G) + (τ ^ 2 / 2) • (F' + G') + τ ^ 3 • R)
    (fp : F₁ = F + τ • F' + τ ^ 2 • A)
    (fm : Fm = F - τ • F' + τ ^ 2 • B)
    (gm : Gm = G - τ • G' + τ ^ 2 • C) :
    ‖u₁ - u₀ - τ • (F₁ + G)‖ ≤ τ ^ 2 / 2 * ‖G' - F'‖ + τ ^ 3 * (‖R‖ + ‖A‖) ∧
    ‖u₁ - u₀ - τ • (((3:ℝ)/4) • F₁ + ((1:ℝ)/4) • Fm +
      ((3:ℝ)/2) • G - ((1:ℝ)/2) • Gm)‖ ≤
      τ ^ 3 * (‖R‖ + (3 / 4 * ‖A‖ + 1 / 4 * ‖B‖) + 1 / 2 * ‖C‖) := by
  constructor
  · have eq : u₁ - u₀ - τ • (F₁ + G) =
        (τ ^ 2 / 2) • (G' - F') + τ ^ 3 • (R - A) := by
      rw [flow, fp]
      module
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < τ ^ 2 / 2), abs_of_pos (by positivity : 0 < τ ^ 3)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_sub_le R A) (by positivity)) _
  · have eq : u₁ - u₀ - τ • (((3:ℝ)/4) • F₁ + ((1:ℝ)/4) • Fm +
        ((3:ℝ)/2) • G - ((1:ℝ)/2) • Gm) =
        τ ^ 3 • (R - (((3:ℝ)/4) • A + ((1:ℝ)/4) • B) + ((1:ℝ)/2) • C) := by
      rw [flow, fp, fm, gm]
      module
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < τ ^ 3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      apply add_le_add_right
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 3 / 4), abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]

#print axioms defects

end NonLocalLib.Application.M1Consistency
