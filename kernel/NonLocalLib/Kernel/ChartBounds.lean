module
public import NonLocalLib.Kernel.AreaShadow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblique projection on a nearly flat patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e n : E} {T J : Set E} {N : E → E} {A : ℝ}

/-- The same multiplicative tolerance controls lengths both ways. -/
def narrow (T : Set E) (n e : E) (A : ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, |⟪n,x-y⟫| ≤
    (1 - 1/A) * |⟪n,e⟫| * dist x y

theorem hit_error (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0)
    (hT : narrow T n e A) {x y} (hx : x ∈ T) (hy : y ∈ T) :
    ‖(hit e n 0 x - hit e n 0 y) - (x-y)‖ ≤ (1-1/A)*dist x y := by
  have h : (hit e n 0 x - hit e n 0 y) - (x-y) =
      (-⟪n,x-y⟫/⟪n,e⟫) • e := by
    rw [hit, hit, zero_sub, zero_sub, inner_sub_right, neg_sub', sub_div, sub_smul]
    abel
  rw [h,norm_smul,he,mul_one,Real.norm_eq_abs,abs_div,abs_neg]
  exact (div_le_iff₀ (abs_pos.mpr ht)).mpr ((hT x hx y hy).trans_eq (by ring))

theorem length_control (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A)
    (hT : narrow T n e A) {x y} (hx : x ∈ T) (hy : y ∈ T) :
    dist (hit e n 0 x) (hit e n 0 y) ≤ A*dist x y ∧
    dist x y ≤ A*dist (hit e n 0 x) (hit e n 0 y) := by
  have ha := zero_lt_one.trans hA
  have hh := (abs_norm_sub_norm_le _ _).trans (hit_error he ht hT hx hy)
  rw [← dist_eq_norm,← dist_eq_norm,abs_le] at hh
  have h := dist_nonneg (x:=x) (y:=y)
  have hp : 1 - 1/A ≤ A - 1 := by
    field_simp
    nlinarith [sq_nonneg (A-1)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hp h]
  rw [← div_le_iff₀' ha, show dist x y / A = 1/A * dist x y by ring]
  linarith

theorem chart_lipschitz (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A)
    (hT : narrow T n e A) :
    LipschitzOnWith A.toNNReal (hit e n 0) T := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (zero_le_one.trans hA.le)]
  exact (length_control he ht hA hT hx hy).1

theorem inverse_distance (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A)
    (hT : narrow T n e A) :
    InjOn (hit e n 0) T := by
  intro x hx y hy h
  have hx := (length_control he ht hA hT hx hy).2
  rw [h,dist_self,mul_zero] at hx
  exact dist_le_zero.mp hx

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shadow_inj (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A)
    (hT : narrow T n e A) :
    InjOn (screenMap e) T := by
  intro x hx y hy h
  apply inverse_distance he ht hA hT hx hy
  rw [← change_screen he ht,← change_screen he ht,h]

#print axioms hit_error
#print axioms length_control
#print axioms chart_lipschitz
#print axioms inverse_distance
#print axioms shadow_inj

end NonLocalLib.Kernel.Slicing
