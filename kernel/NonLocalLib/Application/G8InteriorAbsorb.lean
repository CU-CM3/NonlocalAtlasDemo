module

public import NonLocalLib.Application.G8InteriorLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling all finer averages by the known coarser gradient masses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

theorem base_amount (hg : Integrable g μ) (hr : 0 < r) (hR : r ≤ R)
    (hA : 0 ≤ A) (hw : ∀ z : E, ‖weight z‖ ≤ A)
    (hx : amount μ g (2*R) x ≤ R^dim * B) :
    amount μ (avg μ g R) r x ≤ r^dim * vol₁ * (A*B) := by
  have h := hr.trans_le hR
  refine amount_bound (avg_continuous hg _) hr fun y hy => ?_
  refine (val_bound hg h y hw).trans ?_
  rw [inv_mul_le_iff₀ (by positivity),mul_left_comm (R^dim)]
  exact mul_le_mul_of_nonneg_left ((amount_mono hg (balls hy hR)).trans hx) hA

theorem coarse (h : Weak μ Ω u G F) (hR : 0 < R) (hi : closedBall x (2*R) ⊆ Ω)
    (ha : 0 ≤ A) (hw : ∀ z : E, ‖weight z‖ ≤ A)
    (hm : 0 ≤ M) (hp : ∀ z : E, ‖field z‖ ≤ M)
    (hx : amount μ G (2*R) x ≤ R^dim * B)
    (hs : ∀ j ≤ i, amount μ F (2 * rad R j) x ≤ rad R j ^ dim * C) (j : ℕ) :
    amount μ (avg μ G (rad R j)) (rad R i) x ≤
      rad R i ^ dim * vol₁ * (A*B + 2 * (R-rad R j) * (M*C)) := by
  induction j with
  | zero =>
    rw [rad_zero,sub_self,mul_zero,zero_mul,add_zero]
    exact base_amount h.grad (rad_pos hR _) (rad_le hR _) ha hw hx
  | succ j ih =>
    have hh : closedBall x (2 * max (rad R j) (rad R i)) ⊆ Ω := by
      rw [rad_max hR]
      exact (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left (rad_le hR _) (by norm_num))).trans hi
    have ht := step_amount h (rad_pos hR j) (rad_pos hR i) hh hm hp (C:=C)
      (by rw [rad_max hR]; exact hs _ (min_le_right _ _))
    rw [rad_succ]
    exact (ht.trans (add_le_add ih le_rfl)).trans_eq (by ring)

theorem finer (h : Weak μ Ω u G F) (hR : 0 < R) (hi : closedBall x (2*R) ⊆ Ω)
    (ha : 0 ≤ A) (hw : ∀ z : E, ‖weight z‖ ≤ A)
    (hm : 0 ≤ M) (hp : ∀ z : E, ‖field z‖ ≤ M)
    (hx : amount μ G (2*R) x ≤ R^dim * B) (hc : 0 ≤ C)
    (hs : ∀ j ≤ i, amount μ F (2 * rad R j) x ≤ rad R j ^ dim * C) :
    mass μ * amount μ G (rad R i) x ≤ rad R i ^ dim * vol₁ * (A*B + 2*R*(M*C)) := by
  apply lower h.grad hR
  intro j
  refine (coarse h hR hi ha hw hm hp hx hs j).trans ?_
  have hv := volume_pos μ
  have hr := rad_pos hR i
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [rad_pos hR j]) (by positivity))

theorem iterate (h : Weak μ Ω u G F) (hR : 0 < R) (hi : closedBall x (2*R) ⊆ Ω)
    (ha : 0 ≤ A) (hw : ∀ z : E, ‖weight z‖ ≤ A)
    (hm : 0 ≤ M) (hp : ∀ z : E, ‖field z‖ ≤ M)
    (hx : amount μ G (2*R) x ≤ R^dim * B)
    (hk : 0 ≤ K) (hs : ∀ᵐ y ∂μ.restrict Ω, ‖F y‖ ≤ K * ‖G y‖)
    (hc : 0 ≤ C) (hb : B ≤ C)
    (he : 2^dim * vol₁ * (A*B + 2*R*(M*(K*C))) ≤ mass μ * C)
    (i : ℕ) : amount μ G (2 * rad R i) x ≤ rad R i ^ dim * C := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [rad_zero]
      exact hx.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    | succ i =>
      have hz : ∀ j ≤ i, amount μ F (2*rad R j) x ≤ rad R j ^ dim * (K*C) := by
        intro j hj
        have hi' := (closedBall_subset_closedBall (x:=x)
          (mul_le_mul_of_nonneg_left (rad_le hR j) (by norm_num : (0:ℝ) ≤ 2))).trans hi
        refine (source_amount h.grad h.source hs (ball_subset_closedBall.trans hi')).trans ?_
        exact (mul_le_mul_of_nonneg_left (ih j (by omega)) hk).trans_eq (by ring)
      have hl := finer h hR hi ha hw hm hp hx (by positivity) hz
      rw [rad_succ,show (2:ℝ)*(rad R i/2) = rad R i by ring]
      apply le_of_mul_le_mul_left _ (mass_pos μ)
      refine hl.trans ?_
      have hu := mul_le_mul_of_nonneg_left he
        (show 0 ≤ (rad R i/2)^dim by have := rad_pos hR i; positivity)
      rw [div_pow] at hu ⊢
      convert hu using 1 <;> field_simp

end NonLocalLib.Application.G8.Interior
