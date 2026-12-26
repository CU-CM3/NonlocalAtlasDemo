module

public import NonLocalLib.Application.F4CoverRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, uniformly many scales for the ABP argument

Each annulus has ratio 16. Positions in the dyadic subdivision
therefore increase by four between successive trials. Only the
cutoff index can depend on the order.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

def radius (R : ℝ) (k : ℕ) := R*(1/2:ℝ)^k

theorem radius_pos (hR : 0 < R) (k : ℕ) : 0 < radius R k := by
  unfold radius
  positivity

theorem radius_le (hR : 0 < R) {i j : ℕ} (hij : i ≤ j) :
    radius R j ≤ radius R i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hR.le

theorem radius_succ (R : ℝ) (k : ℕ) : radius R (k+1) = radius R k/2 := by
  rw [radius,radius,pow_succ]
  ring

theorem trial_succ (R : ℝ) (k : ℕ) :
    radius R (4*(k+1)) = radius R (4*k)/16 := by
  rw [show 4*(k+1)=4*k+4 by omega,radius,radius,pow_add]
  ring

theorem cutoff_index (hR : 0 < R) (ha : 0 < α) :
    ∃ N : ℕ, (radius R (4*N))^α < R^α / 2 := by
  have hlim : Tendsto (radius R) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => R*(1/2:ℝ)^k) atTop (𝓝 0)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num)).const_mul R
  have hf : Tendsto (fun k => (radius R k)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using hlim.rpow_const (p := α) (Or.inr ha.le)
  obtain ⟨N,hN⟩ := (hf.eventually (gt_mem_nhds (show 0 < R^α / 2 by positivity))).exists
  exact ⟨N,(Real.rpow_le_rpow (radius_pos hR _).le (radius_le hR (by omega)) ha.le).trans_lt hN⟩

theorem trial (hR : 0 < R) (ha : 0 < α) {N : ℕ}
    (hN : (radius R (4*N))^α < R^α / 2)
    (hl : 0 ≤ L) (hi : Integrable H) (hz : ∀ z, 0 ≤ H z)
    (hh : α * (∫ z, H z) ≤ L * R^α) :
    ∃ k ≤ 4*N, (∫ z in ringAt n (radius R k), H z) ≤ 32*L*(radius R k)^α := by
  rcases hl.eq_or_lt with h0|hl
  · subst L
    rw [zero_mul] at hh
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [mul_zero,zero_mul]
    exact (setIntegral_le_integral hi (ae_of_all _ hz)).trans
      (nonpos_of_mul_nonpos_right hh ha)
  by_contra! h
  let rad (j : ℕ) := radius R (4*j)
  have hdrop (k : ℕ) (hk : k ≤ N) :
      α * (∫ z in ball (0:X) (rad k), H z) ≤ L * (2*(rad k)^α-R^α) := by
    induction k with
    | zero =>
      have hb := setIntegral_le_integral hi (ae_of_all _ hz) (s := ball (0:X) R)
      rw [show rad 0 = R by simp [rad,radius],show 2*R^α-R^α = R^α by ring]
      exact (mul_le_mul_of_nonneg_left hb ha.le).trans hh
    | succ k ih =>
      have hi' := ih (Nat.le_of_succ_le hk)
      have hp : 0 < rad k := radius_pos hR _
      have hcost : α * (32*L*(rad k)^α) < α * ∫ z in ringAt n (rad k), H z :=
        mul_lt_mul_of_pos_left (h (4*k) (by omega)) ha
      have hb : ball (0:X) (rad k/16) ⊆ ball 0 (rad k) := ball_subset_ball (by linarith)
      rw [ringAt,setIntegral_sdiff measurableSet_ball hi.integrableOn hb] at hcost
      rw [show rad (k+1) = rad k/16 from trial_succ _ _]
      linarith [mul_le_mul_of_nonneg_left (ring_step hp ha) hl.le]
  have h' := hdrop N le_rfl
  have ht : (rad N)^α < R^α/2 := hN
  exact (not_lt.mpr (mul_nonneg ha.le (integral_nonneg hz)))
    (h'.trans_lt (mul_neg_of_pos_of_neg hl (by linarith)))

#print axioms trial

def rho (n : ℕ) := 1/(8*Real.sqrt n)

def initial (n : ℕ) (σ : ℝ) := rho n * (2:ℝ)^(-1/(2-σ))

theorem rho_bounds (n : ℕ) [NeZero n] : rho n ∈ Ioc (0:ℝ) (1/8) := by
  have hn : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)
  exact ⟨by unfold rho; positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem initial_bounds (n : ℕ) [NeZero n] (hs : 0 < σ) (hs' : σ < 2) :
    initial n σ ∈ Ioc (0:ℝ) (1/8) ∧ (rho n)^2/2 ≤ initial n σ ^ (2-σ) := by
  obtain ⟨hρ,hρ'⟩ := rho_bounds n
  have ht : 0 < 2-σ := by linarith
  have hn := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) ht.le)
  unfold initial
  refine ⟨⟨by positivity,(mul_le_of_le_one_right hρ.le hn).trans hρ'⟩,?_⟩
  rw [Real.mul_rpow hρ.le (by positivity),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ ht.ne',Real.rpow_neg_one,← div_eq_mul_inv,← Real.rpow_two]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hρ (by linarith) (by linarith)) zero_le_two

end NonLocalLib.Application.F4.ABP
