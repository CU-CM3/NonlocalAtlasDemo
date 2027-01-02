module

public import NonLocalLib.Application.A7BallPolynomial
public import NonLocalLib.Application.A7BallIsotropy
public import NonLocalLib.Application.A7ThresholdVector
public import NonLocalLib.Application.A7BallParity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The exact row minimum and a singular stationary mode
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

def minimum (a : ℝ) := 2 - (2-a)*(5/7)+5/9

variable {f : Space → ℝ} {a : ℝ}

theorem radial_gain (a : ℝ) (hf : Integrable f μ) (hr : Radial f) (x : Space) :
    K a f x = p a (q x)*(∫ y, f y ∂μ) + (∫ y, D a y * f y ∂μ) +
      (14/5*q x-2)*(∫ y, q y * f y ∂μ) := by
  have hz : (∫ y, linearPart a x y * f y ∂μ) = 0 := by
    apply odd_zero
    intro y
    unfold linearPart h
    rw [q_neg,inner_neg_right,hr (-y) y (norm_neg y)]
    ring
  rw [decompose _ hf,isotropy hr (weight_int hf q_cont),hz]
  ring

theorem degree_integral (a : ℝ) : (∫ x, D a x ∂μ) = 5*V/9 + a*(5*V/7) := by
  have he : D a = fun x => (q x)^2 + a*q x := by funext x; unfold D; ring
  have hi : Integrable (fun x => (q x)^2) μ := local_int (q_cont.pow 2)
  rw [he,integral_add hi ((local_int q_cont).const_mul a),
    integral_const_mul,int_q,int_q2]

theorem row_integral (a : ℝ) (x : Space) :
    (∫ y, raw a x y ∂μ) = V*(minimum a + D a x) := by
  have hr : Radial (fun _ : Space => (1:ℝ)) := fun _ _ _ => rfl
  have he := radial_gain a (integrable_const _) hr x
  simp only [K,mul_one,int_one,int_q,degree_integral] at he
  rw [he,minimum,D,p]
  ring

theorem Tuned.raw_mode (ha : Tuned a) (x : Space) :
    K a (ψ a) x = V * (q x - offset a) := by
  have hr : Radial (ψ a) := by
    intro y z h
    unfold ψ D
    rw [radial_q y z h]
  have h₂ : (∫ y, D a y * ψ a y ∂μ) = 5*V/7 - V*offset a := by
    rw [integral_congr_ae ha.balance,integral_sub (local_int q_cont) (integrable_const _),
      int_q,integral_const,smul_eq_mul,V]
  rw [radial_gain a (mem_one ha.vector) hr x,ha.mean,h₂,ha.coefficient]
  ring

theorem Tuned.eigen (ha : Tuned a) :
    ∀ᵐ x ∂μ, K a (ψ a) x = V * D a x * ψ a x := by
  filter_upwards [ha.balance] with x hx
  rw [ha.raw_mode,mul_assoc,hx]

end NonLocalLib.Application.A7.Threshold
