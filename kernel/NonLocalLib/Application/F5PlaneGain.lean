module

public import NonLocalLib.Application.F5PlaneDrop
public import NonLocalLib.Application.F5PlaneReward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local gain from a ball where both translated comparisons improve
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
    {L : ℝ}

theorem High.gain_near (hs : 0 < s) (h : High f L x y)
    (hL : 0 < L) (ht : t < ‖x-y‖/2) (hz : ‖z‖ < 1/2) :
    (second f x z - second f y z)*weight s t z + reward s L (x-y) z ≤
      128*localCost s (1/2) z := by
  have quad : 128*‖z‖^2 * weight s t z ≤ 128*localCost s (1/2) z := by
    rw [localCost,ite_eq_left hz,mul_assoc]
    gcongr
    exact weight_le _ _ _
  apply le_trans _ quad
  by_cases hu : z ∈ ball (x-y) (‖x-y‖/16)
  · rw [reward,indicator_of_mem hu]
    rw [mem_ball,dist_eq_norm] at hu
    obtain ⟨h₁,h₂,_⟩ := h.zone hu
    have hw : (2*‖x-y‖)^exponent H s ≤ weight s t z := by
      rw [weight,ite_eq_left (ht.trans h₁).le]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans (half_pos h.apart) h₁)
        h₂ (exponent_neg H hs).le
    have hb := mul_le_mul_of_nonneg_right (h.drop hL hu hz) (weight_nonneg s t z)
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ L*‖x-y‖/2 by positivity)]
  rw [reward,indicator_of_notMem hu,add_zero]
  exact mul_le_mul_of_nonneg_right (h.same hz) (weight_nonneg _ _ _)

omit [InnerProductSpace ℝ H] in
theorem normalized_scale (ha : 0 ≤ α) (hf : ∀ z, |f z| ≤ gauge α z) :
    AtScale (1+α) 2 f := by
  intro R hR x hx
  apply (hf x).trans
  have u : 0 ≤ 1+α := by positivity
  unfold gauge
  linarith [Real.rpow_le_rpow (norm_nonneg _) hx u,Real.one_le_rpow hR u]

theorem High.gain_far (h : High f L x y) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hb : ∀ z, |f z| ≤ gauge α z) (ht : t < ‖x-y‖/2) (hz : 1/2 ≤ ‖z‖) :
    (second f x z - second f y z)*weight s t z + reward s L (x-y) z ≤
      40*(gauge α z*weight s (1/2) z) := by
  have zero : z ∉ ball (x-y) (‖x-y‖/16) := by
    rw [mem_ball,dist_eq_norm]
    exact fun h' => (h.zone h').2.2.not_ge hz
  rw [reward,indicator_of_notMem zero,add_zero,weight,weight,ite_eq_left hz,
    ite_eq_left (by linarith [h.close] : t ≤ ‖z‖),← mul_assoc]
  have bd (a : H) (hu : ‖a‖ ≤ 1) : |second f a z| ≤ 20*gauge α z := by
    simpa only [Real.one_rpow,mul_one,show (10:ℝ)*2=20 by norm_num] using
      (normalized_scale ha hb).difference (by norm_num) ha ha' le_rfl le_rfl hu z
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [(abs_le.mp (bd x (by linarith [h.left]))).2,
    (abs_le.mp (bd y (by linarith [h.right]))).1]

end NonLocalLib.Application.F5.Planar
