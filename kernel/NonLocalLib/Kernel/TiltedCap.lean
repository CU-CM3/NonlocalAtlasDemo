module
public import NonLocalLib.Kernel.OverlapCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A ball in the intersection forced by a tilted secant to two nearby traces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tilt_secant (h : δ * ‖z-y‖ < ⟪e,z-y⟫) (hn : ‖e-n‖ ≤ δ/2) :
    δ/2 * ‖z-y‖ ≤ ⟪n,z-y⟫ := by
  have hb := (norm_inner_le_norm (𝕜 := ℝ) (e-n) (z-y)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [Real.norm_eq_abs,inner_sub_left] at hb
  linarith [(le_abs_self _).trans hb]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tilted_caps (hl : δ ≤ 1)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hn' : ‖e-n‖ ≤ δ/2) (hm' : ‖e-m‖ ≤ δ/2)
    (h : δ * dist z y < ⟪e,z-y⟫) :
    0 < dist z y ∧ ∃ v, ball v (δ/4 * dist z y) ⊆ capRegion y n (dist z y) ∧
      ball v (δ/4 * dist z y) ⊆ capRegion z (-m) (dist z y) := by
  have hd : 0 < dist z y := dist_pos.mpr (fun he => by simp [he] at h)
  refine ⟨hd,y+(1/2:ℝ) • (z-y),?_,?_⟩
  · apply inside_cap hn
    · rw [add_sub_cancel_left,real_inner_smul_right,dist_eq_norm]
      rw [dist_eq_norm] at h
      linarith [tilt_secant h hn']
    · rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),← dist_eq_norm]
      nlinarith
  · have he : y + (1/2:ℝ) • (z-y) - z = -((1/2:ℝ) • (z-y)) := by module
    apply inside_cap (by rw [norm_neg,hm])
    · rw [he,inner_neg_left,inner_neg_right,neg_neg,real_inner_smul_right,dist_eq_norm]
      rw [dist_eq_norm] at h
      linarith [tilt_secant h hm']
    · rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),← dist_eq_norm]
      nlinarith

#print axioms tilt_secant
#print axioms tilted_caps

end NonLocalLib.Kernel.Slicing
