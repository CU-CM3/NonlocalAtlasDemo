module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P13 · A time-step restriction and stability of a damage statistic

These are conditional numerical models. Neither the exact integrator
nor the fracture-history discretization is inferred from short excerpts.
No published numerical experiment is reproduced.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.P13Damage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modified energy across a step, multiplied by twice the squared time
step. The inner product can incorporate particle masses. -/
def energy (A : E →L[ℝ] E) (τ : ℝ) (u v : E) :=
  ‖v - u‖ ^ 2 + τ ^ 2 * ⟪A u, v⟫

-- claim: P13-result-1@1
/-- Linearized meshfree model with fixed bonds. For a self-adjoint
positive stiffness with upper bound M, prove exact conservation of
the modified energy for central differences and control of step
increments under τ² M < 4. The proof does not cover changing bonds,
loading or a specific crack-growth simulation. -/
theorem stability (A : E →L[ℝ] E) (M τ : ℝ)
    (symm : ∀ u v, ⟪A u, v⟫ = ⟪A v, u⟫)
    (lower : ∀ u, 0 ≤ ⟪A u, u⟫) (upper : ∀ u, ⟪A u, u⟫ ≤ M * ‖u‖ ^ 2)
    (step : τ ^ 2 * M < 4) (x : ℕ → E)
    (update : ∀ n, x (n+2) - x (n+1) = (x (n+1) - x n) - τ ^ 2 • A (x (n+1))) :
    ∀ n, energy A τ (x n) (x (n+1)) = energy A τ (x 0) (x 1) ∧
      ‖x (n+1) - x n‖ ^ 2 ≤ energy A τ (x 0) (x 1) / (1 - τ ^ 2 * M / 4) := by
  have conserve (u v w : E) (eq : w - v = v - u - τ ^ 2 • A v) :
      energy A τ v w = energy A τ u v := by
    have hw : w = v - u - τ ^ 2 • A v + v := sub_eq_iff_eq_add.mp eq
    unfold energy
    rw [eq, hw, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (v - u)]
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, symm u v, real_inner_comm u (A v), real_inner_comm v (A v)]
    ring
  have h (n : ℕ) : energy A τ (x n) (x (n+1)) = energy A τ (x 0) (x 1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (conserve _ _ _ (update n)).trans ih
  intro n
  refine ⟨h n, ?_⟩
  rw [← h n, le_div_iff₀ (by linarith : 0 < 1 - τ ^ 2 * M / 4)]
  generalize x n = u
  generalize x (n+1) = v
  have hs := lower (v + u)
  have hd := upper (v - u)
  simp only [map_add, map_sub, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, symm v u] at hs hd
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg τ), mul_nonneg (sq_nonneg τ) hs]

#print axioms stability

/-- The input at each bond is the largest past excess of stretch over
its critical value. An already broken bond remains broken. -/
def failure (r : ℝ) : ℝ := if 0 < r then 1 else 0

-- claim: P13-result-4@1
/-- Damage-convergence model, using a common reference measure for
bonds. If reconstructed maximum stretch excesses converge almost
everywhere, no positive-weight set is exactly critical, and weights
converge under an integrable bound with positive limiting mass, then
the weighted fraction of failed bonds converges. These are additional
hypotheses, with no check of the plate data or crack path in Figure 4. -/
theorem damage {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s w : ℕ → X → ℝ) (S W B : X → ℝ)
    (hs : ∀ n, AEStronglyMeasurable (s n) μ) (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hb : Integrable B μ) (bound : ∀ n, ∀ᵐ x ∂μ, |w n x| ≤ B x)
    (ls : ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (S x)))
    (lw : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (W x)))
    (critical : ∀ᵐ x ∂μ, S x ≠ 0) (mass : 0 < ∫ x, W x ∂μ) :
    Tendsto (fun n => (∫ x, w n x * failure (s n x) ∂μ) / ∫ x, w n x ∂μ) atTop
      (𝓝 ((∫ x, W x * failure (S x) ∂μ) / ∫ x, W x ∂μ)) := by
  apply Tendsto.div _ _ mass.ne'
  · refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hb ?_
    · apply Eventually.of_forall
      intro n
      have fm : Measurable failure := measurable_const.ite
        (measurableSet_lt measurable_const measurable_id) measurable_const
      exact (hw n).mul ((fm.comp_aemeasurable (hs n).aemeasurable).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [bound n] with x hx
      simp only [Real.norm_eq_abs, failure]
      split <;> simp <;> linarith [abs_nonneg (w n x)]
    · filter_upwards [ls, lw, critical] with x hx hy hz
      apply hy.mul
      rcases lt_or_gt_of_ne hz with hl | hr
      · apply tendsto_const_nhds.congr'
        filter_upwards [hx.eventually_lt_const hl] with n hn
        simp [failure, not_lt.mpr hn.le, not_lt.mpr hl.le]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hx.eventually_const_lt hr] with n hn
        simp [failure, hr, hn]
  · exact tendsto_integral_filter_of_dominated_convergence B (.of_forall hw)
      (.of_forall (fun n => by simpa using bound n)) hb lw

#print axioms damage

end NonLocalLib.Application.P13Damage
