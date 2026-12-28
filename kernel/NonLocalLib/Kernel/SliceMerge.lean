module

public import NonLocalLib.Kernel.SliceAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Coalescence, cancellation and loss of atoms at the boundary -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

open scoped Classical

theorem merge_atoms (D : Set ℝ) {m : ℕ} (x d : Fin m → ℝ) :
    ∃ (J : Finset ℝ) (c : ℝ → ℝ), (∀ t ∈ J, t ∈ D ∧ c t ≠ 0) ∧
      J.card ≤ m ∧ ∀ q : Test D, (∑ i, d i * q.φ (x i)) = ∑ t ∈ J, c t * q.φ t := by
  let S := Finset.univ.image x
  let c := fun t : ℝ => ∑ i with x i = t, d i
  let J := S.filter fun t => t ∈ D ∧ c t ≠ 0
  have hc : S.card ≤ m := Finset.card_image_le.trans (by simp)
  refine ⟨J,c,fun t ht => (Finset.mem_filter.mp ht).2,(Finset.card_filter_le _ _).trans hc,?_⟩
  intro q
  have h : ∀ i ∈ Finset.univ, x i ∈ S := fun _ hi => Finset.mem_image_of_mem x hi
  rw [← Finset.sum_fiberwise_of_maps_to h (fun i => d i*q.φ (x i))]
  have hr : (∑ t ∈ J, c t*q.φ t) = ∑ t ∈ S, c t*q.φ t := by
    apply Finset.sum_filter_of_ne
    intro t _ ht
    exact ⟨by_contra fun h' => ht (by rw [q.zero h',mul_zero]),
      fun h' => ht (by rw [h',zero_mul])⟩
  rw [hr]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold c
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

#print axioms merge_atoms
end NonLocalLib.Kernel.SliceLimit
