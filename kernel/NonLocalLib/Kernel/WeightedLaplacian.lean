module

public import NonLocalLib.Kernel.ModeProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Quadratic forms for both symmetric graph Laplacians -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.GraphOperator
open Finset Module Filter Topology

open scoped RealInnerProductSpace ENNReal
variable {I : Type*} [Fintype I] {w : I → I → ℝ} {d : I → ℝ}

/-- A diagonal change of variable on both sides of a weighted graph
Laplacian. Taking d = 1 gives the unnormalized operator. -/
def op (w : I → I → ℝ) (d : I → ℝ) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun v := WithLp.toLp 2 fun i => d i * ∑ j, w i j * (d i*v i - d j*v j)
  map_add' u v := by
    ext i
    change d i * (∑ j, w i j * (d i*(u i+v i) - d j*(u j+v j))) =
      d i * (∑ j, w i j * (d i*u i - d j*u j)) + d i * (∑ j, w i j * (d i*v i - d j*v j))
    rw [← mul_add,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' t u := by
    ext i
    change d i * (∑ j, w i j * (d i*(t*u i) - d j*(t*u j))) =
      t * (d i * ∑ j, w i j * (d i*u i - d j*u j))
    rw [mul_left_comm t]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairing (hs : ∀ i j, w i j = w j i) (d : I → ℝ) (u v : EuclideanSpace ℝ I) :
    2 * ⟪op w d u,v⟫ =
      ∑ i, ∑ j, w i j * (d i*u i-d j*u j) * (d i*v i-d j*v j) := by
  let f (i j : I) := v i * (d i * (w i j * (d i*u i - d j*u j)))
  have h (i j : I) : w i j * (d i*u i-d j*u j) * (d i*v i-d j*v j) = f i j + f j i := by
    unfold f
    rw [hs j i]
    ring
  have e : ⟪op w d u,v⟫ = ∑ i, ∑ j, f i j := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply]
    unfold f
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_comm _ _
  simp_rw [h,Finset.sum_add_distrib]
  rw [e,two_mul,Finset.sum_comm (f := fun i j => f j i)]

theorem symmetric (hs : ∀ i j, w i j = w j i) (d : I → ℝ) : (op w d).IsSymmetric := by
  intro u v
  rw [real_inner_comm (op w d v)]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [pairing hs,pairing hs]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem positive (hs : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (d : I → ℝ) (u : EuclideanSpace ℝ I) : 0 ≤ ⟪op w d u,u⟫ := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [pairing hs]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    by rw [mul_assoc,← sq]; exact mul_nonneg (hw _ _) (sq_nonneg _)

#print axioms pairing
#print axioms symmetric
#print axioms positive
end NonLocalLib.Kernel.GraphOperator
