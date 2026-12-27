module

public import NonLocalLib.Application.N4MeshMidpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict comparison at the borderline exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s a₀ p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

open E12Energy F1.Endpoint F1.Endpoint.Region


def tilt (K : Set E) (v : E → ℝ) (a t : ℝ) : E × E → ℝ :=
  (K ×ˢ K).indicator fun q =>
    radial a (q.1-q.2) * |v q.1-v q.2| / (1+t*‖q.1-q.2‖)

omit [NormedSpace ℝ E] in
theorem tilt_nn (K : Set E) (v : E → ℝ) (a : ℝ) (ht : 0 ≤ t) (q : E × E) :
    0 ≤ tilt K v a t q :=
  indicator_nonneg (fun _ _ => div_nonneg (mul_nonneg (rad_nn _ _) (abs_nonneg _))
    (by positivity)) _

omit [NormedSpace ℝ E] in
theorem tilt_le (K : Set E) (v : E → ℝ) (a : ℝ) (q : E × E) :
    tilt K v a 1 q ≤ tilt K v a (1/2) q := by
  by_cases h : q ∈ K ×ˢ K
  · unfold tilt
    rw [indicator_of_mem h,indicator_of_mem h]
    exact div_le_div_of_nonneg_left (mul_nonneg (rad_nn _ _) (abs_nonneg _))
      (by positivity) (by linarith only [norm_nonneg (q.1-q.2)])
  simp [tilt,h]

omit [NormedSpace ℝ E] in
theorem tilt_strict (hx : x ∈ K) (hy : y ∈ K) (a : ℝ) (hv : v x ≠ v y) :
    tilt K v a 1 (x,y) < tilt K v a (1/2) (x,y) := by
  have h : (x,y) ∈ K ×ˢ K := ⟨hx,hy⟩
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mt (congrArg v) hv))
  unfold tilt
  rw [indicator_of_mem h,indicator_of_mem h]
  exact div_lt_div_of_pos_left
    (mul_pos (rpow_pos_of_pos hd _) (abs_pos.mpr (sub_ne_zero.mpr hv)))
    (by positivity) (by simp only;linarith)

theorem tilt_split (hc : Convex ℝ K) (v : E → ℝ) (a : ℝ) (q : E × E) :
    tilt K v a (1/2) q ≤ (2:ℝ)^(-a) *
      (tilt K v a 1 (first q) + tilt K v a 1 (first q.swap)) := by
  rcases q with ⟨x,y⟩
  by_cases h : (x,y) ∈ K ×ˢ K
  · have hi : mid x y ∈ K := by
      have h' := hc h.1 h.2 (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      rw [mid_eval]
      convert h' using 1
      module
    have hx : (x,mid x y) ∈ K ×ˢ K := ⟨h.1,hi⟩
    have hy : (y,mid x y) ∈ K ×ˢ K := ⟨h.2,hi⟩
    have hd : ‖y-mid x y‖ = ‖x-mid x y‖ := by
      have h' := mid_dist y x
      rw [mid_swap y x] at h'
      linarith only [mid_dist x y,h',norm_sub_rev x y]
    simp only [tilt,first,Prod.swap_prod_mk,mid_swap y x,indicator_of_mem h,
      indicator_of_mem hx,indicator_of_mem hy,radial,hd,mid_dist x y,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _),one_mul]
    rw [show 1/2*(2*‖x-mid x y‖) = ‖x-mid x y‖ by ring]
    have hab := abs_sub_le (v x) (v (mid x y)) (v y)
    rw [abs_sub_comm (v (mid x y)) (v y)] at hab
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab
      (by positivity : 0 ≤ (2:ℝ)^(-a) * ‖x-mid x y‖^(-a))) (by positivity : 0 ≤ 1+‖x-mid x y‖)).trans_eq ?_
    ring
  rw [tilt,indicator_of_notMem h]
  exact mul_nonneg (by positivity)
    (add_nonneg (tilt_nn _ _ _ zero_le_one _) (tilt_nn _ _ _ zero_le_one _))

end NonLocalLib.Application.N4.Conforming
