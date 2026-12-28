module

public import NonLocalLib.Kernel.SliceSplit
public import NonLocalLib.Kernel.SliceApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A simultaneous budget for the elastic field and the jump count -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

structure Packet (D : Set ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ) (M A B L a b ε : ℝ) where
  W : Chain D f u M A B L ε
  g : ℕ → ℝ
  J : Finset ℕ
  indices : J ⊆ Finset.range W.P.N
  budget : (a-ε)*‖W.P.vector g‖^2 + (b-ε)*J.card ≤ L+ε
  error : ∑ i ∈ Finset.range W.P.N, |W.P.residual W.d g J i| ≤ ε*(L+ε)

theorem packet (W : Chain D f u M A B L ε) (H : Potential f a b) (he : 0 < ε)
    (C : Cut f a b ε) (hh : W.P.h ≤ (ε*f C.low)^2/C.high) :
    Nonempty (Packet D f u M A B L a b ε) := by
  let J := W.P.largeSet W.d C
  let g := W.P.grad W.d C
  have hs : J ⊆ Finset.range W.P.N := Finset.filter_subset _ _
  have h {i : ℕ} (hi : i ∈ Finset.range W.P.N) := W.P.local_bound W.d C H he hh hi
  refine ⟨⟨W,g,J,hs,?_,?_⟩⟩
  · have hJ : (∑ i ∈ Finset.range W.P.N, if i ∈ J then b-ε else 0) = (b-ε)*J.card := by
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hs,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rw [W.P.vector_norm,Finset.mul_sum,← hJ,← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun _ hi => (h hi).1).trans W.cost
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left W.cost he.le)
    rw [Grid.sumCost,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hi => (h hi).2

theorem Data.packet (T : Data D f M A B s z u) (H : Potential f a b) (he : 0 < ε)
    (ha : ε < a) : Nonempty (Packet D f u M A B (lowerLimit D f s z) a b ε) := by
  obtain ⟨C⟩ := H.cut he ha
  have h₁ := C.positive.trans C.lt
  have h₂ := C.floor
  obtain ⟨W,hh⟩ := T.chain H he (show 0 < (ε*f C.low)^2/C.high by positivity)
  exact SliceLimit.packet W H he C hh

#print axioms packet
#print axioms Data.packet
end NonLocalLib.Kernel.SliceLimit
