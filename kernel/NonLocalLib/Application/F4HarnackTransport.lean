module

public import NonLocalLib.Application.F4HarnackTailBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, moving the upper-tail bound to an arbitrary high point

Only the values above the local ceiling matter. Those points stay at
distance at least two radii from every inner evaluation point. The
kernel comparison therefore costs a fixed power of the reciprocal
radius.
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


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {N : ℝ} {w : Space n}

def amplify (n : ℕ) (r : ℝ) := (4/r)^(n+2)

theorem amplify_pos (n : ℕ) (hr : 0 < r) : 0 < amplify n r := by
  unfold amplify
  positivity

theorem weight_shift (hσ : σ ∈ Ioo 0 2) (hr : 0 < r) (hr' : r ≤ 1)
    (hw : ‖w‖ ≤ 3) (hy : 2*r ≤ ‖y‖) (hne : w+y ≠ 0) :
    weight σ y ≤ amplify n r * weight σ (w+y) := by
  have hy' : 0 < ‖y‖ := by linarith
  have hd : 1 ≤ 4/r := (one_le_div hr).mpr (by linarith)
  have hd' : 0 < 4/r := by positivity
  have he : ‖w+y‖ ≤ 4/r * ‖y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith [norm_add_le w y, norm_nonneg (w+y)]
  have hle := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne) he
    (show -(n:ℝ)-σ ≤ 0 by linarith [hσ.1,Nat.cast_nonneg (α := ℝ) n])
  have hcost : (4/r)^((n:ℝ)+σ) ≤ amplify n r := by
    unfold amplify
    rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hd (by linarith [hσ.2])
  rw [Real.mul_rpow hd'.le hy'.le,show -(n:ℝ)-σ = -((n:ℝ)+σ) by ring,
    Real.rpow_neg hd'.le,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm _ ((4/r)^_)]
    at hle
  simp only [weight,Space,finrank_euclideanSpace_fin,show -(n:ℝ)-σ = -((n:ℝ)+σ) by ring]
  exact hle.trans (mul_le_mul_of_nonneg_right hcost (by positivity))

theorem remote_debt (hσ : σ ∈ Ioo 0 2) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hx : ‖x‖ ≤ 1) (hx' : u x ≤ A)
    (hy : ‖y‖ < 1) (hz : z ∈ ball y (2*r)) (hN : A ≤ N)
    (hlocal : ∀ w ∈ ball y (4*r), u w ≤ N) (w : X) :
    debt σ (reverseGap u N) z w ≤
      amplify n r * debt σ (reverseGap u A) x ((z-x)+w) := by
  rw [reverse_debt,reverse_debt,show x+(z-x+w)=z+w by abel]
  have hh := amplify_pos n hr
  by_cases h : u (z+w) ≤ N
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    exact mul_nonneg hh.le (mul_nonneg (weight_nonneg _ _) (le_max_right _ _))
  have hf : 2*r ≤ ‖w‖ := by
    by_contra! h'
    apply h
    exact hlocal _ (mem_ball.mpr (by
      linarith [mem_ball.mp hz,dist_triangle (z+w) z y,show dist (z+w) z = ‖w‖ by simp]))
  have hne : z-x+w ≠ 0 := by
    intro he
    have he' : z+w = x := by rw [show z+w = (z-x+w)+x by abel,he,zero_add]
    exact h (by rw [he']; exact hx'.trans hN)
  have hloc : ‖z-x‖ ≤ 3 := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hz,dist_triangle z y x,dist_triangle y 0 x,
      dist_zero_right y,dist_zero_left x]
  rw [← mul_assoc]
  exact mul_le_mul (weight_shift hσ hr (by linarith) hloc hf hne)
    (max_le_max (by linarith) le_rfl) (le_max_right _ _)
    (mul_nonneg hh.le (weight_nonneg _ _))

theorem Drain.transport (h : Drain σ (reverseGap u A) x T)
    (hu : Measurable u) (hσ : σ ∈ Ioo 0 2) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hx : ‖x‖ ≤ 1) (hx' : u x ≤ A)
    (hy : ‖y‖ < 1) (hz : z ∈ ball y (2*r)) (hN : A ≤ N)
    (hlocal : ∀ w ∈ ball y (4*r), u w ≤ N) :
    Drain σ (reverseGap u N) z (amplify n r * T) := by
  have hp := amplify_pos n hr
  have hcomp : Integrable (fun w => debt σ (reverseGap u A) x ((z-x)+w)) :=
    h.finite.comp_add_left (z-x)
  have hi := hcomp.const_mul (amplify n r)
  have hk := remote_debt hσ hr hr' hx hx' hy hz hN hlocal
  have hi' : Integrable (debt σ (reverseGap u N) z) := by
    refine hi.mono' (debt_meas _ (lift_meas hu.neg _) _).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (debt_nonneg _ _ _ _)]
    exact hk w
  have hh := integral_mono hi' hi hk
  rw [integral_const_mul,integral_add_left_eq_self] at hh
  exact ⟨hi',by linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hσ.2.le),
    mul_le_mul_of_nonneg_left h.bound hp.le]⟩

#print axioms Drain.transport

end NonLocalLib.Application.F4.Weak
