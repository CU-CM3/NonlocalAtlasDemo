module

public import NonLocalLib.Application.I6FifthCharacteristic
public import NonLocalLib.Application.I6GradedTensorState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit height choice for I6 (5.9) at half order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable {s m k Y : ℝ}
    {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Base H F}
    [CompleteSpace H] [CompleteSpace E]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]

theorem half_trace_difference {c : ℝ} (hc : 0 < c) (h : c^2 ≤ m) (hy : 0 < Y) :
    |1/m^(1/2:ℝ) - value (1/2) m Y 0| ≤ (2/c)*Real.exp (-(2*c*Y)) := by
  have hm := (sq_pos_of_pos hc).trans_le h
  let k := Real.sqrt m
  have hk : 0 < k := Real.sqrt_pos.mpr hm
  have hl : c ≤ k := (Real.le_sqrt_of_sq_le h)
  rw [abs_of_nonneg (trace_difference half_range hm hy.le).1,← Real.sqrt_eq_rpow]
  change 1/k - _ ≤ _
  apply le_of_mul_le_mul_left _ hk
  rw [mul_sub,mul_div_cancel₀ _ hk.ne',half_gap_formula hm (Real.sq_sqrt hm.le) hy]
  have ht : Real.exp (2*c*Y) ≤ Real.exp (2*k*Y)+1 := by
    have h' := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl zero_le_two) hy.le)
    exact h'.trans (le_add_of_nonneg_right zero_le_one)
  apply (div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) ht).trans
  rw [Real.exp_neg,← mul_assoc,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by rw [← mul_div_assoc,le_div_iff₀ hc]; linarith) (by positivity)

theorem half_order_tail (D : Slab B E (1/2) Y) {x u : H}
    (hu : fractional B.basis B.e (1/2) x u) :
    ‖u - Mesh.state D.J x‖ ≤ (2/B.c) * Real.exp (-(2*B.c*Y)) * ‖x‖ := by
  have hp := B.pos
  apply Base.sob.norm (B:=B)
  apply (B.at_zero x).transfer _ (by positivity)
  intro i
  have h : ⟪B.basis i,u⟫ = ⟪B.basis i,x⟫ / (B.e i)^(1/2:ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos (B.e_pos i) _).ne',mul_comm]
    exact congrFun hu.2 i
  rw [Real.rpow_zero,one_mul,one_mul,inner_sub_right,h,Mesh.state,ContinuousLinearMap.comp_apply,
    D.coefficient,show ⟪B.basis i,x⟫ / (B.e i)^(1/2:ℝ) - value (1/2) (B.e i) Y 0 * ⟪B.basis i,x⟫ =
      (1/(B.e i)^(1/2:ℝ) - value (1/2) (B.e i) Y 0)*⟪B.basis i,x⟫ by ring,mul_pow]
  have h' := pow_le_pow_left₀ (abs_nonneg _) (half_trace_difference hp (B.low i) D.height) 2
  rw [sq_abs] at h'
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

open Cylinder Mesh
variable [CompleteSpace F] {M : ℕ} {γ : ℝ} {U : Submodule ℝ F} [FiniteDimensional ℝ U]

-- claim: I6-t5-3@1
/-- A sufficient logarithmic height for the full-state estimate
at half order, with c² a positive lower spectral bound. -/
theorem logarithmic_height {L Q N R : ℝ} {n : ℕ} {D : Slab B E (1/2) Y}
    (G : Mesh D U V γ M L) (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q * M)^(n+1))
    {x u : H} (hx : B.sob (1-1/2) x R) (hu : fractional B.basis B.e (1/2) x u)
    (height : (1+1/2)/((n:ℝ)+1) * Real.log N ≤ 2*B.c*Y) :
    ‖u - discrete D.J V x‖ ≤
      ((2/B.c)*B.embed (1-1/2) + rateFactor (1/2) γ L B.c Q) *
        countRate Y (2*(1/2)) (1+1/2) N n * R := by
  have hc := B.pos
  have ht : Real.exp (-(2*B.c*Y)) ≤ countRate Y (2*(1/2)) (1+1/2) N n := by
    rw [countRate,show 2*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
    apply le_trans _ (le_mul_of_one_le_left (Real.rpow_nonneg hN.le _) G.height)
    rw [Real.rpow_def_of_pos hN,Real.exp_le_exp,mul_neg,mul_comm (Real.log N)]
    exact neg_le_neg height
  apply (norm_sub_le_norm_sub_add_norm_sub u (Mesh.state D.J x) _).trans
  have h := (half_order_tail D hu).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by positivity)) (hx.to_L2 (by norm_num))
    (norm_nonneg _) (mul_nonneg (by positivity) ((Real.exp_pos _).le.trans ht)))
  exact (add_le_add h (G.trace_count hN hq count hx)).trans_eq (by unfold rateFactor; ring)

#print axioms half_order_tail
#print axioms logarithmic_height

end NonLocalLib.Application.I6.Graded.Fifth
