module
public import NonLocalLib.Kernel.QuadraticBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform work against bounded tests on a finite measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F G : α → ℝ}

theorem Quadratic.test [IsFiniteMeasure ν] (h : Quadratic ν F C)
    (hg : Measurable G) (hb : ∀ᵐ x ∂ν, |G x| ≤ M) :
    Integrable (fun x => F x * G x) ν ∧
    |∫ x, F x * G x ∂ν| ≤ C + ν.real univ * M^2 := by
  refine ⟨(h.mem.integrable (by norm_num)).mul_bdd (c := M) hg.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb),?_⟩
  have hi := h.mem.integrable_sq
  have hc : Integrable (fun _ => M^2) ν := integrable_const _
  have hm : ∀ᵐ x ∂ν, ‖F x * G x‖ ≤ F x ^ 2 + M^2 := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ?_
    nlinarith [sq_abs (F x),sq_nonneg (|F x|-M)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (show Integrable
    (fun x => F x^2 + M^2) ν from hi.add hc) hm).trans ?_
  rw [integral_add hi hc,integral_const,smul_eq_mul]
  exact add_le_add h.bound le_rfl

#print axioms Quadratic.test

end NonLocalLib.Kernel.BondPassage
