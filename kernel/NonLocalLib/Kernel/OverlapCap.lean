module
public import NonLocalLib.Kernel.CapError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inscribed balls in the overlap of two non-opposite half-balls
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
theorem inside_cap (hn : ‖n‖ = 1) (h : t ≤ ⟪n,z-x⟫) (hl : t + ‖z-x‖ ≤ r) :
    ball z t ⊆ capRegion x n r := by
  intro s hs
  have hs' : ‖z-s‖ < t := by rw [← dist_eq_norm,dist_comm]; exact hs
  constructor
  · exact mem_ball.mpr ((dist_triangle s z x).trans_lt ((add_lt_add_of_lt_of_le
      (mem_ball.mp hs) (le_of_eq (dist_eq_norm z x))).trans_le hl))
  · change 0 < ⟪n,s-x⟫
    have hb := norm_inner_le_norm (𝕜 := ℝ) n (z-s)
    rw [Real.norm_eq_abs,hn,one_mul] at hb
    have he := (le_abs_self _).trans_lt (hb.trans_lt hs')
    rw [inner_sub_right] at h he ⊢
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem overlap_cap (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : n ≠ -m) (x : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → ∃ z,
      ball z (δ*r) ⊆ capRegion x n r ∧ ball z (δ*r) ⊆ capRegion x m r := by
  have ht : 0 < ‖n+m‖ := norm_pos_iff.mpr (fun he => h (eq_neg_of_add_eq_zero_left he))
  have hl : ‖n+m‖ ≤ 2 := (norm_add_le n m).trans (by rw [hn,hm]; norm_num)
  refine ⟨‖n+m‖^2/8,by positivity,fun r hr => ⟨x+(r/4) • (n+m),?_,?_⟩⟩
  all_goals
    apply inside_cap (by assumption)
    · rw [add_sub_cancel_left,real_inner_smul_right,inner_add_right,norm_add_sq_real,hn,hm]
      simp only [real_inner_self_eq_norm_sq,hn,hm,real_inner_comm m n]
      exact le_of_eq (by ring)
    · rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      have ht' : ‖n+m‖^2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ht' hr.le,mul_le_mul_of_nonneg_right hl hr.le]

#print axioms inside_cap
#print axioms overlap_cap

end NonLocalLib.Kernel.Slicing
