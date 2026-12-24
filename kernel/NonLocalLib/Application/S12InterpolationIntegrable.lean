module

public import NonLocalLib.Application.S12InterpolationSymmetry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Integrability on finite horizons without global gradient bounds

At each fixed center a C¹ function is Lipschitz on the closed
physical ball. The constant may depend on this center and on
the horizon. Only the fourth derivative enters the resulting
consistency bounds.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

open scoped ContDiff

variable {δ : ℝ}

theorem SymmetricBonds.grad_transformed (q : SymmetricBonds ν δ)
    {n : ℕ∞ω} (c : ContDiff ℝ n u) (hn : n ≠ 0) (i : ι) (x : ι → ℝ)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g) (iso : ∀ s, ‖g s‖ = ‖s‖) :
    Integrable (fun s => gradRow i u x (g s)) ν := by
  obtain ⟨K,l⟩ := c.contDiffOn.exists_lipschitzOnWith hn
    (convex_closedBall x |δ|) (isCompact_closedBall _ _)
  have a := c.continuous
  apply (q.finite.const_mul (K:ℝ)).mono'
  · change (ι → ℝ) → ℝ at u
    exact (show Continuous (fun s => gradRow i u x (g s)) by
      unfold gradRow inc
      fun_prop).aestronglyMeasurable
  filter_upwards [q.near] with s hs
  have hx := Metric.mem_closedBall_self (x := x) (abs_nonneg δ)
  have hy : x+g s ∈ Metric.closedBall x |δ| := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,iso]
    exact hs.trans (le_abs_self _)
  have e := l.dist_le_mul _ hy _ hx
  rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left,iso] at e
  rw [Real.norm_eq_abs,gradRow,abs_mul]
  have h : |g s i| ≤ ‖s‖ := (coordinate_bound (g s) i).trans_eq (iso _)
  exact (mul_le_mul h e (abs_nonneg _) (norm_nonneg _)).trans
    ((show ‖s‖*(K*‖s‖) = (K:ℝ)*‖s‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (length_dom _) K.coe_nonneg))

theorem SymmetricBonds.grad_integrable (q : SymmetricBonds ν δ)
    {n : ℕ∞ω} (c : ContDiff ℝ n u) (hn : n ≠ 0) (i : ι) (x : ι → ℝ) :
    Integrable (gradRow i u x) ν :=
  q.grad_transformed c hn i x continuous_id (fun _ => rfl)

theorem SymmetricBonds.fourth_recovery (q : SymmetricBonds ν δ) {f g : ScalarMap ι}
    (hf : Measurable f) (hg : Integrable g ν) (hb : 0 ≤ B)
    (b : ∀ s, |f s-g s| ≤ B*‖s‖^4) : Integrable f ν := by
  apply ((q.finite.const_mul (B*δ^2)).add hg.norm).mono' hf.aestronglyMeasurable
  filter_upwards [q.near] with s hs
  apply (norm_le_norm_sub_add (f s) (g s)).trans
  refine add_le_add ?_ le_rfl
  rw [Real.norm_eq_abs]
  refine (b s).trans ?_
  rw [show B*‖s‖^4 = B*‖s‖^2*‖s‖^2 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hs 2) hb) (length_dom s) (sq_nonneg _) (by positivity)

#print axioms SymmetricBonds.grad_integrable

end NonLocalLib.Application.S12.Interpolation
