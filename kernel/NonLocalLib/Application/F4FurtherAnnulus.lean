module

public import NonLocalLib.Application.F4FurtherSelected
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a good annulus before the viscosity patch

A finite choice of scales keeps the positive annulus away from the
center. Thus exterior values on it are the given function itself.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α R L : ℝ} {H : Space n → ℝ}

def ringAt (n : ℕ) (r : ℝ) := ball (0 : Space n) r \ ball 0 (r/16)

theorem ring_step {r : ℝ} (hr : 0 < r) (ha : 0 < α) :
    r^α - (r/16)^α ≤ 16*α*r^α := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  have he := Real.add_one_le_exp (Real.log ((16:ℝ)⁻¹)*α)
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 16⁻¹), Real.log_inv] at he
  rw [div_eq_mul_inv,Real.mul_rpow hr.le (by norm_num),← mul_one_sub,mul_comm (16*α)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

/-- The threshold T is selected before the nonnegative density H.
In the application H depends on the test radius, which is chosen < T/16. -/
theorem good_ring (n : ℕ) (hr : 0 < R) (ha : 0 < α) (hl : 0 < L) :
    ∃ T > (0:ℝ), ∀ H : Space n → ℝ, Integrable H → (∀ z, 0 ≤ H z) →
      α * (∫ z, H z) ≤ L * R^α →
      ∃ r ∈ Icc T R, (∫ z in ringAt n r, H z) ≤ 32*L*r^α := by
  let q := (1/16:ℝ)
  let rad (k : ℕ) := R*q^k
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hp k : 0 < rad k := by unfold rad; positivity
  have hlim : Tendsto rad atTop (𝓝 0) := by
    simpa [rad] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul R
  have hf : Tendsto (fun k => (rad k)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using hlim.rpow_const (p := α) (Or.inr ha.le)
  obtain ⟨N,hN⟩ := (hf.eventually (gt_mem_nhds
    (show 0 < R^α / 2 by positivity))).exists
  refine ⟨rad N,hp _,?_⟩
  intro H hi hz hh
  by_contra! h
  have hdrop (k : ℕ) (hk : k ≤ N) :
      α * (∫ z in ball (0:Space n) (rad k), H z) ≤ L * (2*(rad k)^α-R^α) := by
    induction k with
    | zero =>
      have hb := setIntegral_le_integral hi (ae_of_all _ hz) (s := ball (0:Space n) R)
      rw [show rad 0 = R by simp [rad],show 2*R^α-R^α = R^α by ring]
      exact (mul_le_mul_of_nonneg_left hb ha.le).trans hh
    | succ k ih =>
      have hi' := ih (Nat.le_of_succ_le hk)
      have hk' : rad k ∈ Icc (rad N) R :=
        ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le
          (Nat.le_of_succ_le hk)) hr.le,mul_le_of_le_one_right hr.le (pow_le_one₀ hq.le hq'.le)⟩
      have hcost := mul_lt_mul_of_pos_left (h (rad k) hk') ha
      have hb : ball (0:Space n) (rad k/16) ⊆ ball 0 (rad k) := ball_subset_ball (by linarith [hp k])
      rw [ringAt,setIntegral_sdiff measurableSet_ball hi.integrableOn hb] at hcost
      rw [show rad (k+1) = rad k/16 by unfold rad q; rw [pow_succ]; ring]
      linarith [mul_le_mul_of_nonneg_left (ring_step (hp k) ha) hl.le]
  have h' := hdrop N le_rfl
  exact (not_lt.mpr (mul_nonneg ha.le (integral_nonneg hz)))
    (h'.trans_lt (mul_neg_of_pos_of_neg hl (by linarith)))

#print axioms good_ring

end NonLocalLib.Application.F4.Weak
