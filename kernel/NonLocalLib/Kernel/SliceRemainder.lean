module

public import NonLocalLib.Kernel.SlicePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Drop the transitional increments at a controlled cost -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}
variable (q : Test D)
variable (Y : Packet D f u M A B L a b ε) {K : ℝ}

def Packet.jumps :=
  ∑ i ∈ Y.J, Y.W.d i * q.φ (Y.W.P.t (i+1))

theorem Packet.remainder (hk : 0 < K)
    (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K) :
    |(∑ i ∈ Finset.range Y.W.P.N, Y.W.d i * q.φ (Y.W.P.t (i+1))) -
      (∑ i ∈ Finset.range Y.W.P.N, Y.W.P.h*Y.g i*q.φ (Y.W.P.t (i+1))) -
      Y.jumps q| ≤ ε*(L+ε)*K := by
  let P := Y.W.P
  let v := fun i => q.φ (P.t (i+1))
  have hJ : Y.jumps q =
      ∑ i ∈ Finset.range P.N, (if i ∈ Y.J then Y.W.d i else 0)*v i := by
    simp only [P,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.inter_eq_right.mpr Y.indices]
    rfl
  rw [hJ,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right Y.error hk.le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  change |Y.W.d i * v i - _ * v i - _ * v i| ≤ _
  rw [← sub_mul,← sub_mul,abs_mul]
  have hr : P.t (i+1) ∈ Icc A (B+1) :=
    ⟨P.left _,(P.bounded i (mem_range.mp hi)).trans P.end_le⟩
  exact mul_le_mul_of_nonneg_left (hK _ hr).1 (abs_nonneg _)

theorem Packet.norm_bound (he : ε ≤ 1) (ha : ε ≤ a/2) (hb : ε ≤ b/2)
    (ha' : 0 < a) (hb' : 0 < b) :
    ‖Y.W.P.vector Y.g‖^2 ≤ 2*(L+1)/a ∧
    (Y.J.card:ℝ) ≤ 2*(L+1)/b := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖Y.W.P.vector Y.g‖)
  have h₂ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) Y.J.card)
  have h₃ := mul_nonneg ha'.le (sq_nonneg ‖Y.W.P.vector Y.g‖)
  have h₄ := mul_nonneg hb'.le (Nat.cast_nonneg (α := ℝ) Y.J.card)
  rw [le_div_iff₀ ha',le_div_iff₀ hb']
  constructor <;> linarith only [h₁,h₂,h₃,h₄,Y.budget,he]

#print axioms Packet.remainder
#print axioms Packet.norm_bound
end NonLocalLib.Kernel.SliceLimit
