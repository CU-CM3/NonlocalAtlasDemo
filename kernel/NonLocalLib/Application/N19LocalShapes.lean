module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patch-to-cell maps for averaged tensor interpolation

H is a weighted square-norm space on the patch, V on the cell.
The dual vector for a Taylor average is the integration-by-parts
density divided by the weight. For a directional difference it
is the density of a flux divided by that weight.
-/

@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Local
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    {u v A c p B D hx hy X Y : ℝ}

/-- Upper bounds u and v for the direct and reciprocal masses,
after scaling the patch. No lower bound on either density is needed. -/
structure Bounds (b : ι → H) (l : ι → V) (u v A c : ℝ) : Prop where
  direct : ∀ i, ‖l i‖^2 ≤ u
  dual : ∀ i, ‖b i‖^2 ≤ c^2*v
  product : u*v ≤ A
  positive : 0 ≤ u
  coeff : 0 ≤ c
  weight : 0 ≤ A

def action (b : ι → H) (l : ι → V) (w : H) : V := ∑ i, ⟪w,b i⟫ • l i

def cost (ι : Type*) [Fintype ι] (A c : ℝ) := (Fintype.card ι : ℝ)*c*√A

lemma cost_pos (ι : Type*) [Fintype ι] (A : ℝ) (hc : 0 ≤ c) : 0 ≤ cost ι A c := by
  unfold cost
  positivity

variable {b : ι → H} {l : ι → V}

/-- Use the product condition before summing the individual shapes. -/
theorem stable (h : Bounds b l u v A c) (w : H) :
    ‖action b l w‖ ≤ cost ι A c * ‖w‖ := by
  have hc := h.coeff
  have t (i : ι) : ‖⟪w,b i⟫ • l i‖ ≤ c*√A*‖w‖ := by
    have m : ‖l i‖ * ‖b i‖ ≤ c*√A := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt h.weight]
      apply (mul_le_mul_of_nonneg_right (h.direct i) (sq_nonneg _)).trans
      apply (mul_le_mul_of_nonneg_left (h.dual i) h.positive).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.product (sq_nonneg _)
    rw [norm_smul]
    apply (mul_le_mul_of_nonneg_right (norm_inner_le_norm w (b i)) (norm_nonneg _)).trans
    rw [mul_comm,← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right m (norm_nonneg _)
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => t i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cost]
  ring

lemma residual (h : Bounds b l u v A c) (R : H →ₗ[ℝ] V) (w z : H)
    (restrict : ∀ f, ‖R f‖ ≤ ‖f‖) (reproduce : action b l z = R z)
    (approx : ‖w-z‖ ≤ B) :
    ‖R w-action b l w‖ ≤ (1+cost ι A c)*B := by
  have e : action b l (w-z) = action b l w - action b l z := by
    simp only [action,inner_sub_left,sub_smul,Finset.sum_sub_distrib]
  have d : R w-action b l w = R (w-z)-action b l (w-z) := by
    rw [map_sub,e,reproduce,sub_sub_sub_cancel_right]
  rw [d]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (restrict _) (stable h (w-z))).trans
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left approx (add_nonneg zero_le_one (cost_pos ι A h.coeff))

end NonLocalLib.Application.N19.Local
