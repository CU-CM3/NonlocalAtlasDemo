module

public import NonLocalLib.Application.F4CoverSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, passing from strict tests to a bound outside a prescribed ball

On the inner ball the test cost is linear in the quadratic tilt.
Outside, only the given data enter. Sending the tilt to zero retains
the whole exterior contribution with no additive error.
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

def outsideCost (a b σ : ℝ) (u : X → ℝ) (x p : X) (δ : ℝ) (z : X) :=
  if ‖z‖ < δ then 0 else -cost a b σ u x p δ 1 z

theorem cost_inner (hd : 0 < δ) (hz : ‖z‖ < δ) (he : 0 < ε) :
    cost a b σ u x p δ ε z = weight σ z * (b * (2*ε*‖z‖^2)) := by
  rw [cost,integrand,delta_eq]
  simp only [patch,dist_self,ite_eq_left hd,dist_eq_norm,add_sub_cancel_left,
    sub_right_comm x z x,sub_self,zero_sub,norm_neg,ite_eq_left hz,raised,inner_zero_right,
    inner_neg_right,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero]
  rw [show u x + ⟪p,z⟫ + ε*‖z‖^2 + (u x + -⟪p,z⟫ + ε*‖z‖^2) - 2*u x =
    2*ε*‖z‖^2 by ring]
  have hn : 0 ≤ 2*ε*‖z‖^2 := by positivity
  rw [mix,max_eq_left hn,max_eq_right (neg_nonpos.mpr hn),mul_zero,sub_zero]

theorem cost_outer (hd : 0 < δ) (hz : δ ≤ ‖z‖) :
    cost a b σ u x p δ ε z = integrand b a σ u x z := by
  rw [cost,integrand,integrand,delta_eq,delta_eq]
  simp only [patch,dist_self,ite_eq_left hd,dist_eq_norm,add_sub_cancel_left,
    sub_right_comm x z x,sub_self,zero_sub,norm_neg,ite_eq_right (not_lt.mpr hz),raised,
    inner_zero_right,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero]

theorem cost_identity (hd : 0 < δ) (he : 0 < ε) :
    (fun z => cost a b σ u x p δ ε z + outsideCost a b σ u x p δ z) =
    (fun z => ε * (cost a b σ u x p δ 1 z + outsideCost a b σ u x p δ z)) := by
  funext z
  unfold outsideCost
  split
  next hz =>
    rw [cost_inner hd hz he,cost_inner hd hz zero_lt_one]
    ring
  next hz =>
    rw [cost_outer hd (le_of_not_gt hz),cost_outer hd (le_of_not_gt hz)]
    ring

theorem Touch.tail_le (h : Touch u x p) (hu : Hyp a b σ u f)
    (hd : 0 < δ) (hb : closedBall x δ ⊆ ball (0:X) 1) :
    Integrable (outsideCost a b σ u x p δ) ∧
    (2-σ) * (∫ z, outsideCost a b σ u x p δ z) ≤ f x := by
  let G := cost a b σ u x p δ
  let H := outsideCost a b σ u x p δ
  have hi : Integrable (G 1) := (h.test hu hd hb zero_lt_one).1
  have hj : Integrable H := by
    have eq : H = (ball (0:X) δ)ᶜ.indicator (-G 1) := by
      ext z
      by_cases hz : ‖z‖ < δ <;> simp [H,G,outsideCost,indicator,hz]
    rw [eq]
    exact hi.neg.indicator measurableSet_ball.compl
  refine ⟨hj,?_⟩
  let M := (2-σ) * ((∫ z, G 1 z) + (∫ z, H z))
  have hl : Tendsto (fun ε => f x + ε*M) (𝓝[>] 0) (𝓝 (f x + 0*M)) :=
    (show Continuous (fun ε => f x + ε*M) by fun_prop).continuousAt.continuousWithinAt
  rw [zero_mul,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨hi',ht⟩ := h.test hu hd hb (show 0 < ε from he)
  have eq : (∫ z, G ε z + H z) = ∫ z, ε * (G 1 z + H z) :=
    congrArg (fun g : X → ℝ => ∫ z, g z) (cost_identity hd he)
  rw [integral_add hi' hj,integral_const_mul,integral_add hi hj] at eq
  change -f x ≤ (2-σ) * ∫ z, G ε z at ht
  change (2-σ) * (∫ z, H z) ≤ f x + ε*M
  unfold M
  linarith [congrArg (fun t : ℝ => (2-σ)*t) eq]

#print axioms Touch.tail_le

end NonLocalLib.Application.F4.ABP
