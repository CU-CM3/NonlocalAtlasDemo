module

public import NonLocalLib.Kernel.SlicePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Estimate for the elastic-field quadrature using only the L² bound -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}
variable (q : Test D)

variable {K : ℝ} (P : Grid A B)

theorem cell_pair (g : ℕ → ℝ) (hk : 0 < K)
    (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K)
    {i : ℕ} (hi : i < P.N) :
    |P.h*g i*q.φ (P.t (i+1)) - (∫ x in P.t i..P.t (i+1), P.piece g x*q.φ x)| ≤
      K * P.h * (P.h + P.h * (g i)^2) := by
  have hp := P.pos
  have hle := P.strict.monotone (Nat.le_succ i)
  have hi' : IntervalIntegrable (fun x => P.piece g x*q.φ x) volume (P.t i) (P.t (i+1)) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (P.lt.le.trans P.right)).mpr
      (piece_integrable P g)).mul_continuousOn q.cont.continuousOn).mono_set
        (by rw [uIcc_of_le hle,uIcc_of_le (P.lt.le.trans P.right)]
            exact Icc_subset_Icc (P.left _) (P.bounded i hi))
  rw [mul_assoc P.h,← P.constant i,← intervalIntegral.integral_sub intervalIntegrable_const hi',
    ← Real.norm_eq_abs]
  have hb := (P.bounded i hi).trans P.end_le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((1+(g i)^2)*(K*P.h))) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le hle] at hx
    rw [P.on_cell _ hi hx,← mul_sub,Real.norm_eq_abs,abs_mul]
    have hc := q.lip hK ((P.left _).trans hx.1.le) hb hx.2
    have h₁ : P.t (i+1) - x ≤ P.h := by rw [P.succ]; linarith [hx.1]
    exact mul_le_mul (by nlinarith [sq_abs (g i)]) (hc.trans (mul_le_mul_of_nonneg_left h₁ hk.le))
      (abs_nonneg _) (by positivity)
  · rw [P.succ,add_sub_cancel_left,abs_of_pos hp]
    exact le_of_eq (by ring)

theorem elastic_pair (g : ℕ → ℝ) (hk : 0 < K)
    (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K) :
    |(∑ i ∈ Finset.range P.N, P.h*g i*q.φ (P.t (i+1))) - ⟪P.vector g,q.field⟫| ≤
      K * P.h * ((B+1-A) + ‖P.vector g‖^2) := by
  have hi : IntervalIntegrable (fun x => P.piece g x*q.φ x) volume A P.stop :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (P.lt.le.trans P.right)).mpr
      (piece_integrable P g)).mul_continuousOn q.cont.continuousOn
  rw [P.pair q g,P.split hi,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hs =>
    cell_pair q P g hk hK (mem_range.mp hs)).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← P.vector_norm,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add P.volume le_rfl) (mul_nonneg hk.le P.pos.le)

#print axioms cell_pair
#print axioms elastic_pair
end NonLocalLib.Kernel.SliceLimit
