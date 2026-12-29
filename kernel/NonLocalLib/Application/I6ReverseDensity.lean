module
public import NonLocalLib.Application.I6FifthContraction
public import NonLocalLib.Application.I6FifthForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Reverse relative error in a dense-range argument
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {b : ℝ}

/-- A rescaled trial interchanges the norm on the right-hand side.
The comparison is valid even when the two loads have different sizes. -/
theorem relative_reverse {x y : H} (hr : ‖y-x‖^2 ≤ b * ‖y‖^2) (hb : b < 1) :
    ‖x-(1-b) • y‖^2 ≤ b * ‖x‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [norm_sub_sq_real,real_inner_comm] at hr
  linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb.le)]

theorem reverse_density [CompleteSpace H] (S V : Submodule ℝ H)
    (hb : 0 ≤ b) (ht : b < 1) (dense : Dense (V : Set H))
    (approx : ∀ x ∈ V, ∃ y ∈ S, ‖y-x‖^2 ≤ b * ‖y‖^2) :
    Dense (S : Set H) := by
  apply dense_transfer S V (sub_pos.mpr ht) hb dense
  intro x hx
  obtain ⟨y,hy,hr⟩ := approx x hx
  refine ⟨_,S.smul_mem (1-b) hy,?_⟩
  rw [sub_add_cancel,one_mul]
  exact relative_reverse hr ht

theorem reverse_scaled {x y : H} {c : ℝ} (hc : 0 < c)
    (hr : ‖y-c • x‖^2 ≤ b * ‖y‖^2) :
    ‖c⁻¹ • y - x‖^2 ≤ b * ‖c⁻¹ • y‖^2 := by
  have he : c⁻¹ • y - x = c⁻¹ • (y-c • x) := by
    rw [smul_sub,inv_smul_smul₀ hc.ne']
  rw [he,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

#print axioms relative_reverse
#print axioms reverse_density
#print axioms reverse_scaled

end NonLocalLib.Application.I6.Graded.Fifth
