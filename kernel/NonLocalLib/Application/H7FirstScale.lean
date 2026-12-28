module

public import NonLocalLib.Application.H7WeightScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Compare the two mass coefficients without changing the stiffness or load

The time history in (4.6) telescopes to that of (2.8). A change of normalization must apply to every term in the equation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Comparison

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Application.H7Continue NonLocalLib.Application.H7.Fifth Real Finset

variable {α τ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →ₗ[ℝ] E} {U : ℕ → E} {N : ℕ}

/-- Divide the entire (1.3) row by its positive leading weight, including
the stiffness, history and projected forcing. -/
theorem normalized (ha : 0 < α) (hb : α < 1) (k : ℕ) (F : E) :
    (b α 0 • U (k+1) + τ^α • A (U (k+1)) = history α U (k+1) + τ^α • F) ↔
    (U (k+1) + (τ^α/b α 0) • A (U (k+1)) =
      (b α 0)⁻¹ • history α U (k+1) + (τ^α/b α 0) • F) := by
  have h : b α 0 ≠ 0 := (zero_lt_one.trans (leading_gt_one ha hb)).ne'
  constructor
  · intro e
    have t := congrArg (fun x => (b α 0)⁻¹ • x) e
    simpa only [smul_add,inv_smul_smul₀ h,smul_smul,div_eq_inv_mul] using t
  · intro e
    have t := congrArg (fun x => b α 0 • x) e
    simpa only [smul_add,smul_inv_smul₀ h,smul_smul,mul_div_cancel₀ _ h] using t

theorem separate (ha : 0 < α) (hb : α < 1) {u s r : E}
    (h : b α 0 • u + s = r) (h' : u + s = r) : u = 0 := by
  have e := add_right_cancel (h.trans h'.symm)
  have t : (b α 0-1) • u = 0 := by rw [sub_smul,one_smul,e,sub_self]
  exact (smul_eq_zero.mp t).resolve_left (sub_pos.mpr (leading_gt_one ha hb)).ne'

-- claim: H7-t4-1@1
/-- With zero load, the same nonzero initial value cannot generate
one sequence satisfying both (1.3) and the mass-one row in (4.6).
No restriction on the discrete spatial operator is needed. -/
theorem first_step (ha : 0 < α) (hb : α < 1) (hn : 1 ≤ N) (hi : U 0 ≠ 0)
    (hu : L1Equation α τ N A U) : ¬ Rows 1 α τ N A U := by
  intro hl
  have h₁ := rows_first (rows_L1.mpr hu) hn
  have h₂ := rows_first hl hn
  rw [one_smul] at h₂
  have hz := separate ha hb h₁ h₂
  rw [hz,map_zero,smul_zero,add_zero] at h₂
  exact hi ((smul_eq_zero.mp h₂.symm).resolve_left (zero_lt_one.trans (leading_gt_one ha hb)).ne')

#print axioms normalized
#print axioms first_step

end NonLocalLib.Application.H7.Comparison
