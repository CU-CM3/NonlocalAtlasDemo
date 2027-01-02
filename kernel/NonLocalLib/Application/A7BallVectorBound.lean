module

public import NonLocalLib.Application.A7BallDipole
public import NonLocalLib.Application.A7BallEven
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A strict bound for the two linear angular terms
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f g : Space → ℝ} {a : ℝ}

theorem vector_bound (hf : MemLp f 2 μ) (hg : Continuous g) (hr : Radial g) :
    ‖vector g f‖^2 ≤ ((∫ x, g x^2*(1/q x) ∂μ)/5) * power f := by
  let v := vector g f
  have hm : MemLp (fun x => (g x*⟪v,x⟫)*(1/q x)) 2 μ := weight_mem inv_mem (by fun_prop)
  have he : (∫ x, (g x*⟪v,x⟫)*(1/q x)*(q x*f x) ∂μ) = q v := by
    rw [q,← real_inner_self_eq_norm_sq]
    conv_rhs => arg 2; unfold v
    rw [vector_pair hf hg]
    apply integral_congr_ae
    filter_upwards [regular] with x hx
    have := hx.1
    field_simp
    unfold v
    ring
  have hsq := square_pair hm (weight_mem hf q_cont)
  have hu : (∫ x, (q x*f x)^2 ∂μ) = power f := by simp only [power,mul_pow]
  rw [he,hu,weighted_trace hg hr] at hsq
  have hn : 0 ≤ ∫ x, g x^2*(1/q x) ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (q_nonneg _))
  change q v ≤ _
  rcases (q_nonneg v).eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (div_nonneg hn (by norm_num)) (power_nonneg _)
  exact le_of_mul_le_mul_left (by linarith only [hsq]) hp

theorem weighted_h (a : ℝ) :
    (∫ x, (h a x)^2*(1/q x) ∂μ) =
    ((2-a)^2*(5/3) - 8*(2-a) + 16*(5/7))*V := by
  let b := 2-a
  have he : (fun x => (h a x)^2*(1/q x)) =ᵐ[μ]
      fun x => (b^2*(1/q x) - 8*b) + 16*q x := by
    filter_upwards [regular] with x hx
    have := hx.1
    unfold b h
    field_simp
    ring
  have hi : Integrable (fun x => b^2*(1/q x) - 8*b) μ :=
    (inv_int.const_mul _).sub (integrable_const _)
  rw [integral_congr_ae he,integral_add hi ((local_int q_cont).const_mul _),
    integral_sub (inv_int.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul (16:ℝ),int_inv,int_q,integral_const,smul_eq_mul,V]
  unfold b
  ring

theorem Tuned.bound_constant (ha : Tuned a) :
    (5*V/3 + (∫ x, (h a x)^2*(1/q x) ∂μ))/5 ≤ (49/50)*V := by
  rw [weighted_h]
  have h₁ : ((5/3+(2-a)^2*(5/3) - 8*(2-a) + 16*(5/7))/5) ≤ (49:ℝ)/50 := by
    nlinarith [mul_nonneg ha.pos.le (sub_nonneg.mpr ha.upper),ha.upper]
  linarith only [mul_le_mul_of_nonneg_right h₁ vol_pos.le]

end NonLocalLib.Application.A7.Threshold
